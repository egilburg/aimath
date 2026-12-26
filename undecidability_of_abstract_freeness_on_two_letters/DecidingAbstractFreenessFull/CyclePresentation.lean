module

public import DecidingAbstractFreenessFull.RewriteCriterion
public import DecidingAbstractFreenessFull.HilbertSeries
public import Mathlib.Data.List.Rotate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreenessFull

/-! ### 1. Presentation Exchange Lemma (`ψ₁, ψ₂`) & Ideal Helpers -/

section PresentationHelpers
open scoped Classical

private lemma twoSidedIdeal_sum_mem {R ι : Type*} [Ring R] (I : TwoSidedIdeal R)
    (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ I) : (∑ i ∈ s, f i) ∈ I := by
  induction s using Finset.induction_on with
  | empty => simp [I.zero_mem]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact I.add_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma map_mem_twoSidedIdeal_span_of_ringHom {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (φ : R₁ →+* R₂) (S : Set R₁) {x : R₁} (hx : x ∈ TwoSidedIdeal.span S) :
    φ x ∈ TwoSidedIdeal.span (φ '' S) := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy => exact TwoSidedIdeal.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact TwoSidedIdeal.add_mem _ ih1 ih2
  | neg _ _ ih => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ih
  | left_absorb a _ _ ih => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ih
  | right_absorb b _ _ ih => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ ih

lemma fp_iff_ker_fg_of_surjective {K R G : Type*} [Field K] [Ring R] [Algebra K R]
    [Fintype G] (f : FreeAlgebra K G →ₐ[K] R) (hf : Function.Surjective f) :
    IsFinitelyPresentedAlg K R ↔
      ∃ H : Finset (FreeAlgebra K G),
        TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span (H : Set _) := by
  constructor
  · rintro ⟨n, g, hg, H₀, hH₀⟩
    choose u hu using fun i : Fin n => hf (g (FreeAlgebra.ι K i))
    choose v hv using fun a : G => hg (f (FreeAlgebra.ι K a))
    let U : FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K G := FreeAlgebra.lift K u
    let V : FreeAlgebra K G →ₐ[K] FreeAlgebra K (Fin n) := FreeAlgebra.lift K v
    have hfU : f.comp U = g := by
      ext i
      simp [U, hu i]
    have hgV : g.comp V = f := by
      ext a
      simp [V, hv a]
    let H : Finset (FreeAlgebra K G) :=
      H₀.image U ∪ Finset.univ.image (fun a : G => FreeAlgebra.ι K a - U (V (FreeAlgebra.ι K a)))
    let I : TwoSidedIdeal (FreeAlgebra K G) := TwoSidedIdeal.span (H : Set _)
    refine ⟨H, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx
      have hVx : V x ∈ TwoSidedIdeal.ker g.toRingHom := by
        rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change (g.comp V) x = 0
        rw [hgV, hx]
      rw [hH₀] at hVx
      have hUVx : U (V x) ∈ I := by
        have hmem := map_mem_twoSidedIdeal_span_of_ringHom U.toRingHom (H₀ : Set _) hVx
        have himg : U.toRingHom '' (H₀ : Set _) ⊆ (H : Set _) := by
          rintro _ ⟨y, hy, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem U hy))
        exact TwoSidedIdeal.span_mono himg hmem
      have hdiff : ∀ z : FreeAlgebra K G, z - U (V z) ∈ I := by
        intro z
        induction z using FreeAlgebra.induction with
        | grade0 c =>
          have hc : U (V (algebraMap K (FreeAlgebra K G) c)) = algebraMap K (FreeAlgebra K G) c := by
            rw [AlgHom.commutes, AlgHom.commutes]
          rw [hc, sub_self]
          exact I.zero_mem
        | grade1 a =>
          exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
        | mul x y ihx ihy =>
          have hmul : x * y - U (V (x * y)) =
              (x - U (V x)) * y + U (V x) * (y - U (V y)) := by
            rw [map_mul, map_mul, sub_mul, mul_sub]
            abel
          rw [hmul]
          exact I.add_mem (I.mul_mem_right _ _ ihx) (I.mul_mem_left _ _ ihy)
        | add x y ihx ihy =>
          have hadd : x + y - U (V (x + y)) = (x - U (V x)) + (y - U (V y)) := by
            rw [map_add, map_add]
            abel
          rw [hadd]
          exact I.add_mem ihx ihy
      have hsub := hdiff x
      have hx_eq : x = (x - U (V x)) + U (V x) := by abel
      rw [hx_eq]
      exact I.add_mem hsub hUVx
    · rw [TwoSidedIdeal.span_le]
      intro y hy
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy1 | hy2
      · rcases Finset.mem_image.mp hy1 with ⟨h₀, hh₀, rfl⟩
        change (f.comp U) h₀ = 0
        rw [hfU]
        have hker : h₀ ∈ TwoSidedIdeal.ker g.toRingHom := hH₀ ▸ TwoSidedIdeal.subset_span hh₀
        rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hker
      · rcases Finset.mem_image.mp hy2 with ⟨a, _, rfl⟩
        rw [map_sub]
        change f (FreeAlgebra.ι K a) - (f.comp U) (V (FreeAlgebra.ι K a)) = 0
        rw [hfU]
        change f (FreeAlgebra.ι K a) - (g.comp V) (FreeAlgebra.ι K a) = 0
        rw [hgV, sub_self]
  · rintro ⟨H, hH⟩
    let e := Fintype.equivFin G
    let φ : FreeAlgebra K G ≃ₐ[K] FreeAlgebra K (Fin (Fintype.card G)) := freeAlgebraCongr e
    let f' : FreeAlgebra K (Fin (Fintype.card G)) →ₐ[K] R := f.comp φ.symm.toAlgHom
    refine ⟨Fintype.card G, f', hf.comp φ.symm.surjective, H.image φ, ?_⟩
    apply le_antisymm
    · intro y hy
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hy
      have hker : φ.symm y ∈ TwoSidedIdeal.ker f.toRingHom := by
        rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact hy
      rw [hH] at hker
      have hmem := map_mem_twoSidedIdeal_span_of_ringHom φ.toRingHom (H : Set _) hker
      simpa [AlgEquiv.apply_symm_apply] using hmem
    · rw [TwoSidedIdeal.span_le]
      intro y hy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      rcases hy with ⟨h, hh, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change f (φ.symm (φ h)) = 0
      rw [φ.symm_apply_apply]
      have hker : h ∈ TwoSidedIdeal.ker f.toRingHom := hH ▸ TwoSidedIdeal.subset_span hh
      rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hker

end PresentationHelpers

/-! ### 2. Edge Wrapping, Core Stripping, Cyclic Rotation & Canonical Core Cycles -/

section CoreCycles
open scoped Classical Matrix

def wrapEdge {Alph RuleIdx : Type*} (p s : List Alph)
    (e : List Alph × RuleIdx × List Alph) : List Alph × RuleIdx × List Alph :=
  (p ++ e.1, e.2.1, e.2.2 ++ s)

def wrapCfg {Alph Z : Type*} (p s : List Alph)
    (cfg : OneMarkerCfg Alph Z) : OneMarkerCfg Alph Z :=
  ⟨p ++ cfg.left, cfg.marker, cfg.right ++ s⟩

lemma wrapEdge_injective {Alph RuleIdx : Type*} (p s : List Alph) :
    Function.Injective (wrapEdge (RuleIdx := RuleIdx) p s) := by
  rintro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
  simp only [wrapEdge, Prod.mk.injEq] at h
  rcases h with ⟨hu, rfl, hv⟩
  exact Prod.ext (List.append_cancel_left hu) (Prod.ext rfl (List.append_cancel_right hv))

lemma wrapCfg_injective {Alph Z : Type*} (p s : List Alph) :
    Function.Injective (wrapCfg (Z := Z) p s) := by
  rintro ⟨l₁, z₁, r₁⟩ ⟨l₂, z₂, r₂⟩ h
  simp only [wrapCfg, OneMarkerCfg.mk.injEq] at h
  rcases h with ⟨hl, rfl, hr⟩
  congr 1
  · exact List.append_cancel_left hl
  · exact List.append_cancel_right hr

@[simp]
lemma wrapEdge_nil_nil {Alph RuleIdx : Type*} (e : List Alph × RuleIdx × List Alph) :
    wrapEdge ([] : List Alph) [] e = e := by
  rcases e with ⟨u, ρ, v⟩
  simp [wrapEdge]

lemma wrapEdge_wrapEdge {Alph RuleIdx : Type*} (p₁ p₂ s₁ s₂ : List Alph)
    (e : List Alph × RuleIdx × List Alph) :
    wrapEdge p₁ s₁ (wrapEdge p₂ s₂ e) = wrapEdge (p₁ ++ p₂) (s₂ ++ s₁) e := by
  rcases e with ⟨u, ρ, v⟩
  simp [wrapEdge, List.append_assoc]

lemma source_wrapEdge {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (p s : List Alph)
    (e : List Alph × RuleIdx × List Alph) :
    W.source (wrapEdge p s e) = wrapCfg p s (W.source e) := by
  simp only [WeightedRewriteSystem.source, wrapEdge, wrapCfg]
  by_cases h : (W.lhs e.2.1).markerRight <;> simp [h, List.append_assoc]

lemma target_wrapEdge {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (p s : List Alph)
    (e : List Alph × RuleIdx × List Alph) :
    W.target (wrapEdge p s e) = wrapCfg p s (W.target e) := by
  simp only [WeightedRewriteSystem.target, wrapEdge, wrapCfg]
  by_cases h : (W.rhs e.2.1).markerRight <;> simp [h, List.append_assoc]

lemma isCycle_getElem_pub {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) :
    (∀ t (ht : t + 1 < c.length), W.target c[t] = W.source c[t + 1]) ∧
    (∀ (hne : c ≠ []),
      W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) =
        W.source (c[0]'(List.length_pos_of_ne_nil hne))) := by
  rcases hc with ⟨hne, hfor⟩
  have hmem : ∀ p ∈ c.zip (c.tail ++ [c.head hne]), W.target p.1 = W.source p.2 :=
    List.forall_iff_forall_mem.mp hfor
  rcases c with _ | ⟨a, l⟩
  · exact absurd rfl hne
  · simp only [List.tail_cons, List.head_cons] at hmem
    constructor
    · intro t ht
      simp only [List.length_cons] at ht
      have htl : t < l.length := by omega
      have ht_zip : t < ((a :: l).zip (l ++ [a])).length := by simp; omega
      have hp := hmem _ (List.getElem_mem ht_zip)
      rw [List.getElem_zip] at hp
      simpa [List.getElem_append_left htl] using hp
    · intro _
      have ht_zip : l.length < ((a :: l).zip (l ++ [a])).length := by simp
      have hp := hmem _ (List.getElem_mem ht_zip)
      rw [List.getElem_zip] at hp
      simpa using hp

lemma isCycle_of_getElem_pub {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hne : c ≠ [])
    (hlink : ∀ t (ht : t + 1 < c.length), W.target c[t] = W.source c[t + 1])
    (hwrap : W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) =
      W.source (c[0]'(List.length_pos_of_ne_nil hne))) :
    W.IsCycle c := by
  rcases c with _ | ⟨a, l⟩
  · exact absurd rfl hne
  · refine ⟨hne, List.forall_iff_forall_mem.mpr ?_⟩
    simp only [List.tail_cons, List.head_cons]
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have ht' : t < l.length + 1 := by simpa using ht
    rw [List.getElem_zip]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht') with hlt | heq
    · have hl := hlink t (by simp; omega)
      simpa [List.getElem_append_left hlt] using hl
    · subst heq
      simpa using hwrap

lemma isCycle_map_wrapEdge_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (p s : List Alph)
    (c : List (List Alph × RuleIdx × List Alph)) :
    W.IsCycle (c.map (wrapEdge p s)) ↔ W.IsCycle c := by
  constructor
  · intro hc
    have hne_map : c.map (wrapEdge p s) ≠ [] := hc.1
    have hne : c ≠ [] := fun h => hne_map (by simp [h])
    refine isCycle_of_getElem_pub hne ?_ ?_
    · intro t ht
      have ht' : t + 1 < (c.map (wrapEdge p s)).length := by simpa using ht
      have hlink := (isCycle_getElem_pub hc).1 t ht'
      simp only [List.getElem_map, target_wrapEdge, source_wrapEdge] at hlink
      exact wrapCfg_injective p s hlink
    · have hwrap := (isCycle_getElem_pub hc).2 hne_map
      simp only [List.length_map, List.getElem_map, target_wrapEdge, source_wrapEdge] at hwrap
      exact wrapCfg_injective p s hwrap
  · intro hc
    have hne : c ≠ [] := hc.1
    have hne_map : c.map (wrapEdge p s) ≠ [] := by simp [hne]
    refine isCycle_of_getElem_pub hne_map ?_ ?_
    · intro t ht
      have ht' : t + 1 < c.length := by simpa using ht
      simp only [List.getElem_map, target_wrapEdge, source_wrapEdge]
      rw [(isCycle_getElem_pub hc).1 t ht']
    · simp only [List.length_map, List.getElem_map, target_wrapEdge, source_wrapEdge]
      rw [(isCycle_getElem_pub hc).2 hne]

lemma isSimpleCycle_map_wrapEdge_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (p s : List Alph)
    (c : List (List Alph × RuleIdx × List Alph)) :
    W.IsSimpleCycle (c.map (wrapEdge p s)) ↔ W.IsSimpleCycle c := by
  simp only [WeightedRewriteSystem.IsSimpleCycle, isCycle_map_wrapEdge_iff, List.map_map]
  have hcomp : (W.source ∘ wrapEdge p s) = wrapCfg p s ∘ W.source := by
    ext e
    exact source_wrapEdge W p s e
  rw [hcomp, ← List.map_map (f := W.source) (g := wrapCfg p s),
    List.nodup_map_iff (wrapCfg_injective p s)]

@[simp]
lemma cycleRules_map_wrapEdge {Alph RuleIdx : Type*} (p s : List Alph)
    (c : List (List Alph × RuleIdx × List Alph)) :
    (c.map (wrapEdge p s)).map (fun e => e.2.1) = c.map (fun e => e.2.1) := by
  simp [wrapEdge]

noncomputable def coreEigenspace {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) : Submodule K (Fin r → K) :=
  LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1)))

lemma mem_coreEigenspace_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    v ∈ coreEigenspace W c ↔ (1 - W.cycleProduct (c.map fun e => e.2.1)) *ᵥ v = 0 := by
  simp [coreEigenspace, LinearMap.mem_ker, Matrix.sub_mulVec]

lemma det_sub_cycleProduct_eq_zero_iff_finrank_pos {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) :
    (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0 ↔
      0 < Module.finrank K (coreEigenspace W c) := by
  rw [← Matrix.exists_mulVec_eq_zero_iff, Module.finrank_pos_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_ker⟩
    have hv_mem : v ∈ coreEigenspace W c := (mem_coreEigenspace_iff W c v).mpr hv_ker
    exact ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
  · rintro ⟨⟨v₁, v₂, hne⟩⟩
    exact ⟨v₁.1 - v₂.1, sub_ne_zero.mpr (fun h => hne (Subtype.ext h)),
      (mem_coreEigenspace_iff W c _).mp (Submodule.sub_mem _ v₁.2 v₂.2)⟩

lemma edgeToA₁_wrapEdge {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (p s : List Alph) (e : List Alph × RuleIdx × List Alph) (v : Fin r → K) :
    edgeToA₁ (K := K) (wrapEdge p s e) v =
      embedTapeA (evalWord p) * edgeToA₁ e v * embedTapeA (evalWord s) := by
  simp only [edgeToA₁, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [edgeToWord, wrapEdge, List.map_append, List.append_assoc, evalWord_append,
    embedTapeA_evalWord]
  simp only [← mul_assoc]

lemma cycleFinsupp_eq_zero_of_not_mem {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K)
    {e : List Alph × RuleIdx × List Alph} (he : e ∉ c) :
    cycleFinsupp W c v e = 0 := by
  unfold cycleFinsupp
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finsupp.single_eq_of_ne]
  intro hEq
  exact he (hEq ▸ List.getElem_mem t.2)

lemma cycleFinsupp_support_subset {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    (cycleFinsupp W c v).support ⊆ c.toFinset := by
  intro e he
  by_contra hnot
  exact (Finsupp.mem_support_iff.mp he) (cycleFinsupp_eq_zero_of_not_mem W c v (by simpa using hnot))

lemma cycleFinsupp_getElem_zero {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) (v : Fin r → K) :
    cycleFinsupp W c v (c[0]'(List.length_pos_of_ne_nil hc.1.1)) = v := by
  have hnod : c.Nodup := List.Nodup.of_map W.source hc.2
  unfold cycleFinsupp
  rw [sum_apply, Finset.sum_eq_single ⟨0, List.length_pos_of_ne_nil hc.1.1⟩]
  · simp; rfl
  · intro t' _ ht'
    rw [Finsupp.single_eq_of_ne]
    intro hEq
    exact ht' (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hEq).symm)
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

lemma cycleFinsupp_getElem_of_mem_coreEigenspace {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : v ∈ coreEigenspace W c) :
    ∀ t (ht : t < c.length),
      cycleFinsupp W c v c[t] = W.cycleProduct ((c.take t).map fun e => e.2.1) *ᵥ v := by
  have hnod : c.Nodup := List.Nodup.of_map W.source hc.2
  have hnod_src : (c.map W.source).Nodup := hc.2
  have hlink := (isCycle_getElem_pub hc.1).1
  have hwrap := (isCycle_getElem_pub hc.1).2 hc.1.1
  have hker : W.evalHom (cycleElement W c v) = 0 :=
    evalHom_cycleElement_eq_zero W hc ((mem_coreEigenspace_iff W c v).mp hv)
  have hbal := (evalHom_edgeSum_eq_zero_iff W (cycleFinsupp W c v)).mp hker
  have hsupp := cycleFinsupp_support_subset W c v
  have hto : c.toFinset = Finset.univ.image (fun k : Fin c.length => c[k.1]) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k.1, k.2, rfl⟩
  intro t
  induction t with
  | zero =>
    intro ht
    simpa [WeightedRewriteSystem.cycleProduct] using cycleFinsupp_getElem_zero W hc v
  | succ t ih =>
    intro ht
    have ht_lt : t < c.length := by omega
    have hbal_t := hbal (W.source c[t + 1])
    have hLHS : ∀ i,
        (∑ e ∈ (cycleFinsupp W c v).support with W.source e = W.source c[t + 1],
          cycleFinsupp W c v e i) = cycleFinsupp W c v c[t + 1] i := by
      intro i
      rw [Finset.sum_subset (Finset.filter_subset_filter _ hsupp)]
      · rw [Finset.sum_filter, hto, Finset.sum_image]
        · rw [Finset.sum_eq_single (⟨t + 1, ht⟩ : Fin c.length)]
          · simp
          · intro k _ hne
            rw [ite_eq_right]
            intro hsrc
            apply hne
            have hsrc' : (c.map W.source)[k.1]'(by simp) =
                (c.map W.source)[t + 1]'(by simp; exact ht) := by
              simpa using hsrc
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnod_src).mp hsrc')
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro k₁ _ k₂ _ hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hEq)
      · intro e he hnot
        have hnot' : e ∉ (cycleFinsupp W c v).support := fun h =>
          hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp he).2⟩)
        rw [Finsupp.notMem_support_iff.mp hnot']
        simp
    have hRHS : ∀ i,
        (∑ e ∈ (cycleFinsupp W c v).support with W.target e = W.source c[t + 1],
          (W.weight e.2.1 *ᵥ cycleFinsupp W c v e) i) =
          (W.weight c[t].2.1 *ᵥ cycleFinsupp W c v c[t]) i := by
      intro i
      rw [Finset.sum_subset (Finset.filter_subset_filter _ hsupp)]
      · rw [Finset.sum_filter, hto, Finset.sum_image]
        · rw [Finset.sum_eq_single (⟨t, ht_lt⟩ : Fin c.length)]
          · exact ite_eq_left (hlink t ht)
          · intro k _ hne
            rw [ite_eq_right]
            intro htgt
            by_cases hk : k.1 + 1 < c.length
            · rw [hlink k.1 hk] at htgt
              have hsrc' : (c.map W.source)[k.1 + 1]'(by simp; exact hk) =
                  (c.map W.source)[t + 1]'(by simp; exact ht) := by
                simpa using htgt
              have heq := (List.Nodup.getElem_inj_iff hnod_src).mp hsrc'
              exact hne (Fin.ext (by simpa using Nat.succ.inj heq))
            · have hk_last : k.1 = c.length - 1 := by omega
              have htgt' : W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hc.1.1) Nat.one_pos)) =
                  W.source c[t + 1] := by
                simpa [hk_last] using htgt
              rw [hwrap] at htgt'
              have hsrc' : (c.map W.source)[0]'(by simp; exact List.length_pos_of_ne_nil hc.1.1) =
                  (c.map W.source)[t + 1]'(by simp; exact ht) := by
                simpa using htgt'
              have heq := (List.Nodup.getElem_inj_iff hnod_src).mp hsrc'
              omega
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro k₁ _ k₂ _ hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hEq)
      · intro e he hnot
        have hnot' : e ∉ (cycleFinsupp W c v).support := fun h =>
          hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp he).2⟩)
        rw [Finsupp.notMem_support_iff.mp hnot']
        simp
    have hstep : cycleFinsupp W c v c[t + 1] = W.weight c[t].2.1 *ᵥ cycleFinsupp W c v c[t] := by
      ext i
      have hb := hbal_t i
      rw [hLHS i, hRHS i] at hb
      exact hb
    rw [hstep, ih ht_lt]
    have htake : c.take (t + 1) = c.take t ++ [c[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some]
    rw [htake, List.map_append, List.map_singleton, cycleProduct_concat, Matrix.mulVec_mulVec]

lemma cycleElement_eq_sum_getElem {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : v ∈ coreEigenspace W c) :
    cycleElement W c v =
      ∑ t : Fin c.length,
        edgeToA₁ c[t.1] (W.cycleProduct ((c.take t.1).map fun e => e.2.1) *ᵥ v) := by
  have hnod : c.Nodup := List.Nodup.of_map W.source hc.2
  have hsupp := cycleFinsupp_support_subset W c v
  unfold cycleElement edgeSum Finsupp.sum
  rw [Finset.sum_subset hsupp]
  · symm
    calc
      ∑ t : Fin c.length, edgeToA₁ c[t.1] (W.cycleProduct ((c.take t.1).map fun e => e.2.1) *ᵥ v)
        = ∑ t : Fin c.length, edgeToA₁ c[t.1] (cycleFinsupp W c v c[t.1]) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [cycleFinsupp_getElem_of_mem_coreEigenspace W hc hv t.1 t.2]
      _ = ∑ e ∈ Finset.univ.image (fun t : Fin c.length => c[t.1]),
            edgeToA₁ e (cycleFinsupp W c v e) := by
            rw [Finset.sum_image]
            intro t₁ _ t₂ _ hEq
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hEq)
      _ = ∑ e ∈ c.toFinset, edgeToA₁ e (cycleFinsupp W c v e) := by
            congr 1; ext e
            simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
              List.mem_iff_getElem]
            constructor
            · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, rfl⟩
            · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  · intro e _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot]
    simp [edgeToA₁]

lemma cycleElement_map_wrapEdge {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (p s : List Alph)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : v ∈ coreEigenspace W c) :
    cycleElement W (c.map (wrapEdge p s)) v =
      embedTapeA (evalWord p) * cycleElement W c v * embedTapeA (evalWord s) := by
  have hc_wrap : W.IsSimpleCycle (c.map (wrapEdge p s)) :=
    (isSimpleCycle_map_wrapEdge_iff W p s c).mpr hc
  have hv_wrap : v ∈ coreEigenspace W (c.map (wrapEdge p s)) := by
    rw [mem_coreEigenspace_iff, cycleRules_map_wrapEdge]
    exact (mem_coreEigenspace_iff W c v).mp hv
  rw [cycleElement_eq_sum_getElem W hc hv, cycleElement_eq_sum_getElem W hc_wrap hv_wrap,
    Finset.mul_sum, Finset.sum_mul]
  let eFin : Fin c.length ≃ Fin (c.map (wrapEdge p s)).length :=
    (Fin.castOrderIso (List.length_map _).symm).toEquiv
  refine (Finset.sum_equiv eFin (fun _ => by simp) fun t _ => ?_).symm
  have htake : ((c.map (wrapEdge p s)).take t.1).map (fun e => e.2.1) =
      (c.take t.1).map (fun e => e.2.1) := by
    rw [← List.map_take, List.map_map]
    rfl
  change embedTapeA (evalWord p) *
      edgeToA₁ c[t.1] (W.cycleProduct ((c.take t.1).map fun e => e.2.1) *ᵥ v) *
      embedTapeA (evalWord s) =
    edgeToA₁ ((c.map (wrapEdge p s))[t.1]'(by simp))
      (W.cycleProduct (((c.map (wrapEdge p s)).take t.1).map fun e => e.2.1) *ᵥ v)
  rw [htake, List.getElem_map, edgeToA₁_wrapEdge]

lemma cycleElement_add_core {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v₁ v₂ : Fin r → K} (hv₁ : v₁ ∈ coreEigenspace W c) (hv₂ : v₂ ∈ coreEigenspace W c) :
    cycleElement W c (v₁ + v₂) = cycleElement W c v₁ + cycleElement W c v₂ := by
  have hsum : v₁ + v₂ ∈ coreEigenspace W c := Submodule.add_mem _ hv₁ hv₂
  rw [cycleElement_eq_sum_getElem W hc hv₁, cycleElement_eq_sum_getElem W hc hv₂,
    cycleElement_eq_sum_getElem W hc hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mulVec_add]
  simp only [edgeToA₁, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma cycleElement_smul_core {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    (a : K) {v : Fin r → K} (hv : v ∈ coreEigenspace W c) :
    cycleElement W c (a • v) = a • cycleElement W c v := by
  have hsm : a • v ∈ coreEigenspace W c := Submodule.smul_mem _ a hv
  rw [cycleElement_eq_sum_getElem W hc hv, cycleElement_eq_sum_getElem W hc hsm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mulVec_smul]
  simp only [edgeToA₁, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

lemma coeff_edgeToWord_cycleElement {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K)
    (e : List Alph × RuleIdx × List Alph) (j : Fin r) :
    coeff (edgeToWord e j) (cycleElement W c v) = cycleFinsupp W c v e j :=
  coeff_edgeToWord_edgeSum e j (cycleFinsupp W c v)

/-! #### 2.1 Core Stripping -/

private lemma left_prefix_source {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    e.1 <+: (W.source e).left := by
  simp only [WeightedRewriteSystem.source]
  split_ifs
  · exact ⟨[(W.lhs e.2.1).tape], rfl⟩
  · exact List.prefix_rfl

private lemma left_prefix_target {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    e.1 <+: (W.target e).left := by
  simp only [WeightedRewriteSystem.target]
  split_ifs
  · exact ⟨[(W.rhs e.2.1).tape], rfl⟩
  · exact List.prefix_rfl

private lemma right_suffix_source {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    e.2.2 <:+ (W.source e).right := by
  simp only [WeightedRewriteSystem.source]
  split_ifs
  · exact List.suffix_rfl
  · exact ⟨[(W.lhs e.2.1).tape], rfl⟩

private lemma right_suffix_target {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    e.2.2 <:+ (W.target e).right := by
  simp only [WeightedRewriteSystem.target]
  split_ifs
  · exact List.suffix_rfl
  · exact ⟨[(W.rhs e.2.1).tape], rfl⟩

private lemma take_eq_of_prefix_of_le {α : Type*} {u v w : List α} {L : ℕ}
    (hu : u <+: w) (hv : v <+: w) (hLu : L ≤ u.length) (hLv : L ≤ v.length) :
    u.take L = v.take L := by
  rcases hu with ⟨tu, htu⟩
  rcases hv with ⟨tv, htv⟩
  have h1 : w.take L = u.take L := by
    rw [← htu, List.take_append_of_le_length hLu]
  have h2 : w.take L = v.take L := by
    rw [← htv, List.take_append_of_le_length hLv]
  exact h1.symm.trans h2

lemma isCycle_common_prefix_suffix {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) :
    ∃ (p s : List Alph) (c₀ : List (List Alph × RuleIdx × List Alph)),
      c = c₀.map (wrapEdge p s) ∧
      (∃ e ∈ c₀, e.1 = []) ∧
      (∃ e ∈ c₀, e.2.2 = []) := by
  have hne : c ≠ [] := hc.1
  have hc_ne : c.toFinset.Nonempty := ⟨c.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  obtain ⟨eL, heL_mem, heL_min⟩ := Finset.exists_min_image c.toFinset (fun e => e.1.length) hc_ne
  obtain ⟨eR, heR_mem, heR_min⟩ := Finset.exists_min_image c.toFinset (fun e => e.2.2.length) hc_ne
  have heL_c : eL ∈ c := List.mem_toFinset.mp heL_mem
  have heR_c : eR ∈ c := List.mem_toFinset.mp heR_mem
  let L := eL.1.length
  let R := eR.2.2.length
  have hL_le : ∀ e ∈ c, L ≤ e.1.length := fun e he => heL_min e (List.mem_toFinset.mpr he)
  have hR_le : ∀ e ∈ c, R ≤ e.2.2.length := fun e he => heR_min e (List.mem_toFinset.mpr he)
  have hlink := (isCycle_getElem_pub hc).1
  have htake_eq : ∀ t (ht : t < c.length),
      c[t].1.take L = (c[0]'(List.length_pos_of_ne_nil hne)).1.take L := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht_lt : t < c.length := by omega
      have h1 : c[t].1.take L = c[t + 1].1.take L := by
        have hstep := hlink t ht
        have hp1 : c[t].1 <+: (W.target c[t]).left := left_prefix_target W c[t]
        have hp2 : c[t + 1].1 <+: (W.source c[t + 1]).left := left_prefix_source W c[t + 1]
        rw [hstep] at hp1
        exact take_eq_of_prefix_of_le hp1 hp2
          (hL_le _ (List.getElem_mem ht_lt)) (hL_le _ (List.getElem_mem ht))
      exact h1.symm.trans (ih ht_lt)
  have hrev_take_eq : ∀ t (ht : t < c.length),
      c[t].2.2.reverse.take R = (c[0]'(List.length_pos_of_ne_nil hne)).2.2.reverse.take R := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht_lt : t < c.length := by omega
      have h1 : c[t].2.2.reverse.take R = c[t + 1].2.2.reverse.take R := by
        have hstep := hlink t ht
        have hs1 : c[t].2.2.reverse <+: (W.target c[t]).right.reverse :=
          List.reverse_prefix.mpr (right_suffix_target W c[t])
        have hs2 : c[t + 1].2.2.reverse <+: (W.source c[t + 1]).right.reverse :=
          List.reverse_prefix.mpr (right_suffix_source W c[t + 1])
        rw [hstep] at hs1
        exact take_eq_of_prefix_of_le hs1 hs2
          (by simpa using hR_le _ (List.getElem_mem ht_lt))
          (by simpa using hR_le _ (List.getElem_mem ht))
      exact h1.symm.trans (ih ht_lt)
  let p : List Alph := (c[0]'(List.length_pos_of_ne_nil hne)).1.take L
  let s : List Alph := ((c[0]'(List.length_pos_of_ne_nil hne)).2.2.reverse.take R).reverse
  have hs_len : s.length = R := by
    simp [s, List.length_take, hR_le _ (List.getElem_mem (List.length_pos_of_ne_nil hne))]
  have hfor_p : ∀ e ∈ c, e.1.take L = p := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
    exact htake_eq t ht
  have hfor_s : ∀ e ∈ c, e.2.2.reverse.take R = s.reverse := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [s, List.reverse_reverse]
    exact hrev_take_eq t ht
  let c₀ := c.map fun e => (e.1.drop L, e.2.1, e.2.2.take (e.2.2.length - R))
  refine ⟨p, s, c₀, ?_, ?_, ?_⟩
  · conv_lhs => rw [← List.map_id c]
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply, id_eq, wrapEdge]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · rw [← hfor_p e he, List.take_append_drop]
    · have hrev : e.2.2.reverse = s.reverse ++ e.2.2.reverse.drop R := by
        rw [← hfor_s e he, List.take_append_drop]
      have hrev2 := congrArg List.reverse hrev
      simp only [List.reverse_reverse, List.reverse_append] at hrev2
      have hlen_e : e.2.2.length = (e.2.2.reverse.drop R).reverse.length + s.length := by
        have := congrArg List.length hrev2
        simpa [List.length_append] using this
      have hlen_sub : e.2.2.length - R = (e.2.2.reverse.drop R).reverse.length := by
        omega
      have htake_rev : e.2.2.take (e.2.2.length - R) = (e.2.2.reverse.drop R).reverse := by
        rw [hlen_sub]
        conv_lhs => arg 2; rw [hrev2]
        exact List.take_left
      rw [htake_rev, ← hrev2]
  · refine ⟨(eL.1.drop L, eL.2.1, eL.2.2.take (eL.2.2.length - R)),
      List.mem_map.mpr ⟨eL, heL_c, rfl⟩, ?_⟩
    simp [L]
  · refine ⟨(eR.1.drop L, eR.2.1, eR.2.2.take (eR.2.2.length - R)),
      List.mem_map.mpr ⟨eR, heR_c, rfl⟩, ?_⟩
    simp [R]

lemma exists_coreCycle_of_isSimpleCycle {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) :
    ∃ (p s : List Alph) (c₀ : List (List Alph × RuleIdx × List Alph)),
      W.IsCoreCycle c₀ ∧ c = c₀.map (wrapEdge p s) := by
  obtain ⟨p, s, c₀, hc_eq, hL, hR⟩ := isCycle_common_prefix_suffix W hc.1
  have hc₀ : W.IsSimpleCycle c₀ := (isSimpleCycle_map_wrapEdge_iff W p s c₀).mp (hc_eq ▸ hc)
  exact ⟨p, s, c₀, ⟨hc₀, hL, hR⟩, hc_eq⟩

lemma core_wrapEdge_unique {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {p₁ p₂ s₁ s₂ : List Alph} {c₁ c₂ : List (List Alph × RuleIdx × List Alph)}
    (hc₁ : W.IsCoreCycle c₁) (hc₂ : W.IsCoreCycle c₂)
    (heq : c₁.map (wrapEdge p₁ s₁) = c₂.map (wrapEdge p₂ s₂)) :
    p₁ = p₂ ∧ s₁ = s₂ ∧ c₁ = c₂ := by
  have hp_len : p₁.length = p₂.length := by
    have h2 : p₂.length ≤ p₁.length := by
      rcases hc₁.2.1 with ⟨e₁, he₁, he₁_nil⟩
      have hmem : wrapEdge p₁ s₁ e₁ ∈ c₂.map (wrapEdge p₂ s₂) := by
        rw [← heq]; exact List.mem_map_of_mem he₁
      rcases List.mem_map.mp hmem with ⟨e₂, _, he_eq⟩
      have hlen := congrArg (fun e : List Alph × RuleIdx × List Alph => e.1.length) he_eq
      simp only [wrapEdge, List.length_append, he₁_nil, List.length_nil, add_zero] at hlen
      omega
    have h1 : p₁.length ≤ p₂.length := by
      rcases hc₂.2.1 with ⟨e₂, he₂, he₂_nil⟩
      have hmem : wrapEdge p₂ s₂ e₂ ∈ c₁.map (wrapEdge p₁ s₁) := by
        rw [heq]; exact List.mem_map_of_mem he₂
      rcases List.mem_map.mp hmem with ⟨e₁, _, he_eq⟩
      have hlen := congrArg (fun e : List Alph × RuleIdx × List Alph => e.1.length) he_eq
      simp only [wrapEdge, List.length_append, he₂_nil, List.length_nil, add_zero] at hlen
      omega
    omega
  have hs_len : s₁.length = s₂.length := by
    have h2 : s₂.length ≤ s₁.length := by
      rcases hc₁.2.2 with ⟨e₁, he₁, he₁_nil⟩
      have hmem : wrapEdge p₁ s₁ e₁ ∈ c₂.map (wrapEdge p₂ s₂) := by
        rw [← heq]; exact List.mem_map_of_mem he₁
      rcases List.mem_map.mp hmem with ⟨e₂, _, he_eq⟩
      have hlen := congrArg (fun e : List Alph × RuleIdx × List Alph => e.2.2.length) he_eq
      simp only [wrapEdge, List.length_append, he₁_nil, List.length_nil, zero_add] at hlen
      omega
    have h1 : s₁.length ≤ s₂.length := by
      rcases hc₂.2.2 with ⟨e₂, he₂, he₂_nil⟩
      have hmem : wrapEdge p₂ s₂ e₂ ∈ c₁.map (wrapEdge p₁ s₁) := by
        rw [heq]; exact List.mem_map_of_mem he₂
      rcases List.mem_map.mp hmem with ⟨e₁, _, he_eq⟩
      have hlen := congrArg (fun e : List Alph × RuleIdx × List Alph => e.2.2.length) he_eq
      simp only [wrapEdge, List.length_append, he₂_nil, List.length_nil, zero_add] at hlen
      omega
    omega
  rcases hc₁.2.1 with ⟨e₁, he₁, he₁_nil⟩
  have hmem₁ : wrapEdge p₁ s₁ e₁ ∈ c₂.map (wrapEdge p₂ s₂) := by
    rw [← heq]; exact List.mem_map_of_mem he₁
  rcases List.mem_map.mp hmem₁ with ⟨e₂, _, he_eq1⟩
  have hp_eq : p₁ = p₂ := by
    have h1 := congrArg (fun e : List Alph × RuleIdx × List Alph => e.1) he_eq1
    simp only [wrapEdge, he₁_nil, List.append_nil] at h1
    have he2_len : e₂.1.length = 0 := by
      have hlen := congrArg List.length h1
      rw [List.length_append] at hlen
      omega
    rw [List.length_eq_zero_iff.mp he2_len, List.append_nil] at h1
    exact h1.symm
  rcases hc₁.2.2 with ⟨f₁, hf₁, hf₁_nil⟩
  have hmem₂ : wrapEdge p₁ s₁ f₁ ∈ c₂.map (wrapEdge p₂ s₂) := by
    rw [← heq]; exact List.mem_map_of_mem hf₁
  rcases List.mem_map.mp hmem₂ with ⟨f₂, _, he_eq2⟩
  have hs_eq : s₁ = s₂ := by
    have h2 := congrArg (fun e : List Alph × RuleIdx × List Alph => e.2.2) he_eq2
    simp only [wrapEdge, hf₁_nil, List.nil_append] at h2
    have hf2_len : f₂.2.2.length = 0 := by
      have hlen := congrArg List.length h2
      rw [List.length_append] at hlen
      omega
    rw [List.length_eq_zero_iff.mp hf2_len, List.nil_append] at h2
    exact h2.symm
  subst hp_eq hs_eq
  refine ⟨rfl, rfl, List.map_injective_iff.mpr (wrapEdge_injective p₁ s₁) heq⟩

/-! #### 2.2 Cyclic Rotation & `outdegLeOne` Uniqueness -/

lemma isCycle_rotate {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) (k : ℕ) :
    W.IsCycle (c.rotate k) := by
  have hne : c ≠ [] := hc.1
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hne
  have hne_rot : c.rotate k ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_rotate, List.length_nil] at this
    omega
  have hlink := (isCycle_getElem_pub hc).1
  have hwrap := (isCycle_getElem_pub hc).2 hne
  have hstep : ∀ (idx : ℕ) (hidx : idx < c.length),
      W.target (c[idx]'hidx) = W.source (c[(idx + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
    intro idx hidx
    by_cases h1 : idx + 1 < c.length
    · have hmod : (idx + 1) % c.length = idx + 1 := Nat.mod_eq_of_lt h1
      simpa [hmod] using hlink idx h1
    · have hid : idx = c.length - 1 := by omega
      have hmod : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      subst hid
      simpa [hmod] using hwrap
  refine isCycle_of_getElem_pub hne_rot ?_ ?_
  · intro t ht
    rw [List.length_rotate] at ht
    rw [List.getElem_rotate, List.getElem_rotate]
    have hidx : (t + 1 + k) % c.length = ((t + k) % c.length + 1) % c.length := by
      rw [Nat.add_mod ((t + k) % c.length) 1, Nat.mod_mod, ← Nat.add_mod]
      congr 1; ring
    simp_rw [hidx]
    exact hstep ((t + k) % c.length) (Nat.mod_lt _ hpos)
  · have hlen : (c.rotate k).length = c.length := List.length_rotate _ _
    rw [List.getElem_rotate, List.getElem_rotate]
    have hidx : (0 + k) % c.length = (((c.rotate k).length - 1 + k) % c.length + 1) % c.length := by
      rw [hlen, Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
      have : c.length - 1 + k + 1 = k + c.length := by omega
      rw [this, Nat.add_mod_right, zero_add]
    simp_rw [hidx]
    exact hstep (((c.rotate k).length - 1 + k) % c.length) (Nat.mod_lt _ hpos)

lemma isSimpleCycle_rotate {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) (k : ℕ) :
    W.IsSimpleCycle (c.rotate k) := by
  refine ⟨isCycle_rotate hc.1 k, ?_⟩
  rw [List.map_rotate]
  exact List.nodup_rotate.mpr hc.2

lemma isCoreCycle_rotate {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCoreCycle c) (k : ℕ) :
    W.IsCoreCycle (c.rotate k) := by
  refine ⟨isSimpleCycle_rotate hc.1 k, ?_, ?_⟩
  · rcases hc.2.1 with ⟨e, he, he1⟩
    exact ⟨e, List.mem_rotate.mpr he, he1⟩
  · rcases hc.2.2 with ⟨e, he, he2⟩
    exact ⟨e, List.mem_rotate.mpr he, he2⟩

lemma cycleProduct_append {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (a b : List RuleIdx) :
    W.cycleProduct (a ++ b) = W.cycleProduct b * W.cycleProduct a := by
  induction b using List.reverseRecOn with
  | nil => simp [WeightedRewriteSystem.cycleProduct]
  | append_singleton b ρ ih =>
    rw [← List.append_assoc, cycleProduct_concat, cycleProduct_concat, ih, Matrix.mul_assoc]

lemma cycleProduct_isUnit_det {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (rs : List RuleIdx) :
    IsUnit (W.cycleProduct rs).det := by
  induction rs using List.reverseRecOn with
  | nil => simp [WeightedRewriteSystem.cycleProduct]
  | append_singleton rs ρ ih =>
    rw [cycleProduct_concat, Matrix.det_mul]
    exact (W.weight_invertible ρ).mul ih

noncomputable def rotateEigenspaceEquiv {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (k : ℕ) :
    coreEigenspace W c ≃ₗ[K] coreEigenspace W (c.rotate k) := by
  by_cases hc : c = []
  · subst hc
    exact LinearEquiv.refl K _
  · let m := k % c.length
    have hm_le : m ≤ c.length := Nat.le_of_lt (Nat.mod_lt _ (List.length_pos_of_ne_nil hc))
    let A : Matrix (Fin r) (Fin r) K := W.cycleProduct ((c.take m).map fun e => e.2.1)
    let B : Matrix (Fin r) (Fin r) K := W.cycleProduct ((c.drop m).map fun e => e.2.1)
    have hrot : c.rotate k = c.drop m ++ c.take m := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take hm_le]
    have hP1 : W.cycleProduct (c.map fun e => e.2.1) = B * A := by
      have hsplit : c = c.take m ++ c.drop m := (List.take_append_drop m c).symm
      conv_lhs => rw [hsplit, List.map_append, cycleProduct_append]
    have hP2 : W.cycleProduct ((c.rotate k).map fun e => e.2.1) = A * B := by
      rw [hrot, List.map_append, cycleProduct_append]
    have hA_unit : IsUnit A.det := cycleProduct_isUnit_det W _
    have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
    have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
    have hmem : ∀ v : Fin r → K,
        v ∈ coreEigenspace W c ↔ A *ᵥ v ∈ coreEigenspace W (c.rotate k) := by
      intro v
      rw [mem_coreEigenspace_iff, mem_coreEigenspace_iff, hP1, hP2]
      have hmul : (1 - A * B) *ᵥ (A *ᵥ v) = A *ᵥ ((1 - B * A) *ᵥ v) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc A B A]
      rw [hmul]
      constructor
      · intro hv; rw [hv, Matrix.mulVec_zero]
      · intro hv
        have := congrArg (fun x => A⁻¹ *ᵥ x) hv
        rwa [Matrix.mulVec_mulVec, hAiA, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact
      { toFun := fun v => ⟨A *ᵥ v.1, (hmem v.1).mp v.2⟩
        map_add' := fun v₁ v₂ => Subtype.ext (Matrix.mulVec_add A v₁.1 v₂.1)
        map_smul' := fun a v => Subtype.ext (Matrix.mulVec_smul A a v.1)
        invFun := fun w => ⟨A⁻¹ *ᵥ w.1, (hmem (A⁻¹ *ᵥ w.1)).mpr (by
          rw [Matrix.mulVec_mulVec, hAAi, Matrix.one_mulVec]; exact w.2)⟩
        left_inv := fun v => Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, hAiA, Matrix.one_mulVec])
        right_inv := fun w => Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, hAAi, Matrix.one_mulVec]) }

lemma finrank_coreEigenspace_rotate {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (k : ℕ) :
    Module.finrank K (coreEigenspace W (c.rotate k)) = Module.finrank K (coreEigenspace W c) :=
  (rotateEigenspaceEquiv W c k).symm.finrank_eq

lemma rotateEigenspaceEquiv_apply {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : c ≠ []) (k : ℕ)
    (v : coreEigenspace W c) :
    (rotateEigenspaceEquiv W c k v).1 =
      W.cycleProduct ((c.take (k % c.length)).map fun e => e.2.1) *ᵥ v.1 := by
  simp [rotateEigenspaceEquiv, hc]

lemma cycleElement_rotate {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) (k : ℕ)
    {v : Fin r → K} (hv : v ∈ coreEigenspace W c) :
    cycleElement W (c.rotate k) (rotateEigenspaceEquiv W c k ⟨v, hv⟩).1 =
      cycleElement W c v := by
  let m := k % c.length
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
  have hm_lt : m < c.length := Nat.mod_lt _ hpos
  let A : Matrix (Fin r) (Fin r) K := W.cycleProduct ((c.take m).map fun e => e.2.1)
  have hc_rot : W.IsSimpleCycle (c.rotate k) := isSimpleCycle_rotate hc k
  let v' := (rotateEigenspaceEquiv W c k ⟨v, hv⟩).1
  have hv' : v' ∈ coreEigenspace W (c.rotate k) := (rotateEigenspaceEquiv W c k ⟨v, hv⟩).2
  have hv'_eq : v' = A *ᵥ v := rotateEigenspaceEquiv_apply W hc.1.1 k ⟨v, hv⟩
  rw [cycleElement_eq_sum_getElem W hc hv, cycleElement_eq_sum_getElem W hc_rot hv']
  have hlen_rot : (c.rotate k).length = c.length := List.length_rotate _ _
  let eLen : Fin (c.rotate k).length ≃ Fin c.length := (Fin.castOrderIso hlen_rot).toEquiv
  let σ0 : Fin c.length ≃ Fin c.length :=
    { toFun := fun t' => ⟨(t'.1 + m) % c.length, Nat.mod_lt _ hpos⟩
      invFun := fun t => ⟨(t.1 + (c.length - m)) % c.length, Nat.mod_lt _ hpos⟩
      left_inv := fun t' => Fin.ext (by
        dsimp only
        rw [Nat.add_mod ((t'.1 + m) % c.length), Nat.mod_mod, ← Nat.add_mod]
        have h1 : t'.1 + m + (c.length - m) = t'.1 + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t'.2])
      right_inv := fun t => Fin.ext (by
        dsimp only
        rw [Nat.add_mod ((t.1 + (c.length - m)) % c.length), Nat.mod_mod, ← Nat.add_mod]
        have h1 : t.1 + (c.length - m) + m = t.1 + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]) }
  let σ : Fin (c.rotate k).length ≃ Fin c.length := eLen.trans σ0
  refine Finset.sum_equiv σ (fun _ => by simp) fun t' _ => ?_
  have ht'_lt : t'.1 < c.length := by simpa [hlen_rot] using t'.2
  have hσ_val : (σ t').1 = (t'.1 + m) % c.length := rfl
  have hget : (c.rotate k)[t'.1] = c[(t'.1 + m) % c.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
    congr 1
    rw [Nat.add_mod t'.1 k, Nat.mod_eq_of_lt ht'_lt]
  change edgeToA₁ ((c.rotate k)[t'.1])
      (W.cycleProduct (((c.rotate k).take t'.1).map fun e => e.2.1) *ᵥ v') =
    edgeToA₁ (c[(σ t').1]'(σ t').2)
      (W.cycleProduct ((c.take (σ t').1).map fun e => e.2.1) *ᵥ v)
  simp_rw [hσ_val]
  rw [hget, hv'_eq, Matrix.mulVec_mulVec]
  congr 1
  have hrot_split : c.rotate k = c.drop m ++ c.take m := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take (le_of_lt hm_lt)]
  let t0 : ℕ := t'.1
  change (W.cycleProduct (((c.rotate k).take t0).map fun e => e.2.1) * A) *ᵥ v =
    W.cycleProduct ((c.take ((t0 + m) % c.length)).map fun e => e.2.1) *ᵥ v
  by_cases hcase : t0 + m < c.length
  · have hmod : (t0 + m) % c.length = t0 + m := Nat.mod_eq_of_lt hcase
    have htake1 : (c.rotate k).take t0 = (c.drop m).take t0 := by
      rw [hrot_split, List.take_append_of_le_length (by simp [List.length_drop]; omega)]
    have htake2 : c.take m ++ (c.drop m).take t0 = c.take (m + t0) := by
      rw [← List.take_append_drop m (c.take (m + t0)), List.take_take,
        min_eq_left (Nat.le_add_right m t0), List.drop_take, Nat.add_sub_cancel_left]
    rw [hmod, htake1, ← cycleProduct_append, ← List.map_append, htake2, Nat.add_comm m t0]
  · have hge : c.length ≤ t0 + m := Nat.le_of_not_lt hcase
    have hmod : (t0 + m) % c.length = t0 + m - c.length := by
      have hlt2 : t0 + m < 2 * c.length := by omega
      have hdiv : (t0 + m) / c.length = 1 :=
        Nat.div_eq_of_lt_le (by simpa using hge) hlt2
      have hdm := Nat.div_add_mod (t0 + m) c.length
      rw [hdiv, mul_one] at hdm
      omega
    have htake1 : (c.rotate k).take t0 = c.drop m ++ c.take (t0 + m - c.length) := by
      rw [hrot_split, List.take_append, List.take_of_length_le (by simp [List.length_drop]; omega),
        List.length_drop, List.take_take, min_eq_left (by omega)]
      congr 2; omega
    have hprod_eq : W.cycleProduct (((c.rotate k).take t0).map fun e => e.2.1) * A =
        W.cycleProduct ((c.take (t0 + m - c.length)).map fun e => e.2.1) *
          W.cycleProduct (c.map fun e => e.2.1) := by
      rw [htake1, List.map_append, cycleProduct_append, Matrix.mul_assoc,
        ← cycleProduct_append, ← List.map_append, List.take_append_drop]
    rw [hmod, hprod_eq, ← Matrix.mulVec_mulVec]
    have hfix : W.cycleProduct (c.map fun e => e.2.1) *ᵥ v = v := by
      have hmem := (mem_coreEigenspace_iff W c v).mp hv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmem
      exact hmem.symm
    rw [hfix]

lemma simpleCycle_eq_rotate_of_mem_source {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₁ c₂ : List (List Alph × RuleIdx × List Alph)}
    (hc₁ : W.IsSimpleCycle c₁) (hc₂ : W.IsSimpleCycle c₂)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < c₁.length) (hk₂ : k₂ < c₂.length)
    (hsrc : W.source c₁[k₁] = W.source c₂[k₂]) :
    c₁.rotate k₁ = c₂.rotate k₂ := by
  let a₁ := c₁.rotate k₁
  let a₂ := c₂.rotate k₂
  have ha₁ : W.IsSimpleCycle a₁ := isSimpleCycle_rotate hc₁ k₁
  have ha₂ : W.IsSimpleCycle a₂ := isSimpleCycle_rotate hc₂ k₂
  have ha₁_pos : 0 < a₁.length := List.length_pos_of_ne_nil ha₁.1.1
  have ha₂_pos : 0 < a₂.length := List.length_pos_of_ne_nil ha₂.1.1
  have h0 : a₁[0] = a₂[0] := by
    apply hout
    change W.source (c₁.rotate k₁)[0] = W.source (c₂.rotate k₂)[0]
    rw [List.getElem_rotate, List.getElem_rotate]
    simpa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] using hsrc
  have hlink₁ := (isCycle_getElem_pub ha₁.1).1
  have hlink₂ := (isCycle_getElem_pub ha₂.1).1
  have heq_lt : ∀ t (ht₁ : t < a₁.length) (ht₂ : t < a₂.length), a₁[t] = a₂[t] := by
    intro t
    induction t with
    | zero => intro _ _; exact h0
    | succ t ih =>
      intro ht₁ ht₂
      have ih' := ih (by omega) (by omega)
      apply hout
      rw [← hlink₁ t ht₁, ← hlink₂ t ht₂, ih']
  have hlen : a₁.length = a₂.length := by
    rcases lt_trichotomy a₁.length a₂.length with hlt | heq | hgt
    · exfalso
      have hlast : W.target a₁[a₁.length - 1] = W.source a₁[0] :=
        (isCycle_getElem_pub ha₁.1).2 ha₁.1.1
      have hstep : W.target a₂[a₁.length - 1] = W.source a₂[a₁.length] := by
        simpa [Nat.sub_add_cancel ha₁_pos] using hlink₂ (a₁.length - 1) (by omega)
      have heq_last : a₁[a₁.length - 1] = a₂[a₁.length - 1] :=
        heq_lt (a₁.length - 1) (by omega) (by omega)
      rw [← heq_last, hlast, h0] at hstep
      have hsrc' : (a₂.map W.source)[0]'(by simp; exact ha₂_pos) =
          (a₂.map W.source)[a₁.length]'(by simp; exact hlt) := by
        simpa using hstep
      have h0_eq := (List.Nodup.getElem_inj_iff ha₂.2).mp hsrc'
      omega
    · exact heq
    · exfalso
      have hlast : W.target a₂[a₂.length - 1] = W.source a₂[0] :=
        (isCycle_getElem_pub ha₂.1).2 ha₂.1.1
      have hstep : W.target a₁[a₂.length - 1] = W.source a₁[a₂.length] := by
        simpa [Nat.sub_add_cancel ha₂_pos] using hlink₁ (a₂.length - 1) (by omega)
      have heq_last : a₁[a₂.length - 1] = a₂[a₂.length - 1] :=
        heq_lt (a₂.length - 1) (by omega) (by omega)
      rw [heq_last, hlast, ← h0] at hstep
      have hsrc' : (a₁.map W.source)[0]'(by simp; exact ha₁_pos) =
          (a₁.map W.source)[a₂.length]'(by simp; exact hgt) := by
        simpa using hstep
      have h0_eq := (List.Nodup.getElem_inj_iff ha₁.2).mp hsrc'
      omega
  exact List.ext_getElem hlen fun i hi₁ hi₂ => heq_lt i hi₁ hi₂

lemma simpleCycle_is_rotate_of_mem {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₁ c₂ : List (List Alph × RuleIdx × List Alph)}
    (hc₁ : W.IsSimpleCycle c₁) (hc₂ : W.IsSimpleCycle c₂)
    {e : List Alph × RuleIdx × List Alph} (he₁ : e ∈ c₁) (he₂ : e ∈ c₂) :
    ∃ k < c₁.length, c₁.rotate k = c₂ := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp he₁
  obtain ⟨k₂, hk₂, he₂_eq⟩ := List.mem_iff_getElem.mp he₂
  have hrot := simpleCycle_eq_rotate_of_mem_source W hout hc₁ hc₂ hk₁ hk₂ (congrArg W.source he₂_eq.symm)
  have hrot2 : c₂ = (c₂.rotate k₂).rotate (c₂.length - k₂) := by
    rw [List.rotate_rotate]
    have : k₂ + (c₂.length - k₂) = c₂.length := by omega
    rw [this, List.rotate_length]
  rw [← hrot, List.rotate_rotate] at hrot2
  have hpos : 0 < c₁.length := List.length_pos_of_ne_nil hc₁.1.1
  refine ⟨(k₁ + (c₂.length - k₂)) % c₁.length, Nat.mod_lt _ hpos, ?_⟩
  rw [List.rotate_mod]
  exact hrot2.symm

/-! #### 2.3 Canonical Core Cycles (`IsMinStart`) & `coreCycleSeries` -/

noncomputable def cfgRank {Alph Z : Type*} [Fintype Alph] [Fintype Z]
    (cfg : OneMarkerCfg Alph Z) : ℕ :=
  Encodable.encode
    (cfg.left.map (fun a => (Fintype.equivFin Alph a).1),
     (Fintype.equivFin Z cfg.marker).1,
     cfg.right.map (fun a => (Fintype.equivFin Alph a).1))

lemma cfgRank_injective {Alph Z : Type*} [Fintype Alph] [Fintype Z] :
    Function.Injective (cfgRank (Alph := Alph) (Z := Z)) := by
  rintro ⟨l₁, z₁, r₁⟩ ⟨l₂, z₂, r₂⟩ h
  have h' := Encodable.encode_injective h
  simp only [Prod.mk.injEq] at h'
  rcases h' with ⟨hl, hz, hr⟩
  have hfin : Function.Injective (fun a : Alph => (Fintype.equivFin Alph a).1) :=
    fun a b hab => (Fintype.equivFin Alph).injective (Fin.ext hab)
  have hl' := List.map_injective_iff.mpr hfin hl
  have hr' := List.map_injective_iff.mpr hfin hr
  have hz' : z₁ = z₂ := (Fintype.equivFin Z).injective (Fin.ext hz)
  subst hl' hr' hz'
  rfl

def WeightedRewriteSystem.IsMinStart {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) : Prop :=
  ∃ h : c ≠ [], ∀ e ∈ c.tail, cfgRank (W.source (c.head h)) < cfgRank (W.source e)

def WeightedRewriteSystem.IsCanonCore {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) : Prop :=
  W.IsCoreCycle c ∧ W.IsMinStart c

lemma exists_rotate_isMinStart {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) :
    ∃ k < c.length, W.IsMinStart (c.rotate k) := by
  have hne : c ≠ [] := hc.1.1
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hne
  have hfin : (Finset.univ : Finset (Fin c.length)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin c.length))
      (fun t => cfgRank (W.source c[t.1])) hfin
  refine ⟨k.1, k.2, ?_⟩
  have hne_rot : c.rotate k.1 ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_rotate, List.length_nil] at this
    omega
  refine ⟨hne_rot, fun e he => ?_⟩
  have hnod_src : (c.rotate k.1 |>.map W.source).Nodup := (isSimpleCycle_rotate hc k.1).2
  obtain ⟨t, ht, he_eq⟩ := List.mem_iff_getElem.mp he
  have hhead : (c.rotate k.1).head hne_rot = (c.rotate k.1)[0]'(List.length_pos_of_ne_nil hne_rot) :=
    List.head_eq_getElem hne_rot
  have htail_len : (c.rotate k.1).tail.length = c.length - 1 := by
    simp [List.length_tail, List.length_rotate]
  have ht_pos : t + 1 < (c.rotate k.1).length := by
    rw [List.length_rotate]; omega
  have he_get : e = (c.rotate k.1)[t + 1] := by
    rw [← he_eq, List.getElem_tail]
  have hidx_lt : (t + 1 + k.1) % c.length < c.length := Nat.mod_lt _ hpos
  rw [hhead, he_get, List.getElem_rotate, List.getElem_rotate]
  have hmod0 : (0 + k.1) % c.length = k.1 := by simpa using Nat.mod_eq_of_lt k.2
  simp_rw [hmod0]
  have hle : cfgRank (W.source c[k.1]) ≤ cfgRank (W.source (c[(t + 1 + k.1) % c.length]'hidx_lt)) :=
    hk_min ⟨(t + 1 + k.1) % c.length, hidx_lt⟩ (Finset.mem_univ _)
  have hne_rank : cfgRank (W.source c[k.1]) ≠
      cfgRank (W.source (c[(t + 1 + k.1) % c.length]'hidx_lt)) := by
    intro hEq
    have hsrc_eq := cfgRank_injective hEq
    have hsrc0 : (c.rotate k.1 |>.map W.source)[0]'(by simp [List.length_rotate]; exact hpos) =
        W.source c[k.1] := by
      simp [List.getElem_rotate, Nat.mod_eq_of_lt k.2]
    have hsrct : (c.rotate k.1 |>.map W.source)[t + 1]'(by simp [List.length_rotate]; omega) =
        W.source (c[(t + 1 + k.1) % c.length]'hidx_lt) := by
      simp [List.getElem_rotate]
    have hidx := (List.Nodup.getElem_inj_iff hnod_src).mp (hsrc0.trans (hsrc_eq.trans hsrct.symm))
    omega
  exact lt_of_le_of_ne hle hne_rank

lemma eq_of_isMinStart_of_rotate {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c₁ c₂ : List (List Alph × RuleIdx × List Alph)}
    (hm₁ : W.IsMinStart c₁) (hm₂ : W.IsMinStart c₂)
    {k : ℕ} (hrot : c₁.rotate k = c₂) :
    c₁ = c₂ := by
  rcases hm₁ with ⟨hne₁, hmin₁⟩
  rcases hm₂ with ⟨hne₂, hmin₂⟩
  let m := k % c₁.length
  have hpos : 0 < c₁.length := List.length_pos_of_ne_nil hne₁
  have hm_lt : m < c₁.length := Nat.mod_lt _ hpos
  by_cases hm0 : m = 0
  · rw [← List.rotate_mod] at hrot
    change c₁.rotate m = c₂ at hrot
    rw [hm0, List.rotate_zero] at hrot
    exact hrot
  · exfalso
    have hc₂_head : c₂.head hne₂ = c₁[m] := by
      rw [List.head_eq_getElem hne₂]
      simp only [← hrot, List.getElem_rotate, zero_add]
      rfl
    have hm_tail : c₁[m] ∈ c₁.tail := by
      refine List.mem_iff_getElem.mpr ⟨m - 1, by simp [List.length_tail]; omega, ?_⟩
      rcases c₁ with _ | ⟨a, l⟩
      · exact absurd rfl hne₁
      · rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨m', hm_eq⟩
        simp [hm_eq]
    have hlt1 : cfgRank (W.source (c₁.head hne₁)) < cfgRank (W.source c₁[m]) := hmin₁ _ hm_tail
    have hhead_mem : c₁.head hne₁ ∈ c₂ := by
      rw [← hrot, List.mem_rotate]
      exact List.head_mem hne₁
    rcases c₂ with _ | ⟨b, l₂⟩
    · exact absurd rfl hne₂
    · have hhead_cases := List.mem_cons.mp hhead_mem
      rcases hhead_cases with heq | hmem_tail
      · have h1 : c₁.head hne₁ = (b :: l₂).head hne₂ := heq
        rw [hc₂_head] at h1
        rw [h1] at hlt1
        exact lt_irrefl _ hlt1
      · have hlt2 : cfgRank (W.source ((b :: l₂).head hne₂)) < cfgRank (W.source (c₁.head hne₁)) :=
          hmin₂ _ hmem_tail
        rw [hc₂_head] at hlt2
        exact lt_asymm hlt1 hlt2

lemma canonCore_eq_of_mem_source {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₁ c₂ : List (List Alph × RuleIdx × List Alph)}
    (hc₁ : W.IsCanonCore c₁) (hc₂ : W.IsCanonCore c₂)
    {e₁ e₂ : List Alph × RuleIdx × List Alph} (he₁ : e₁ ∈ c₁) (he₂ : e₂ ∈ c₂)
    (hsrc : W.source e₁ = W.source e₂) :
    c₁ = c₂ := by
  have he_eq : e₁ = e₂ := hout hsrc
  subst he_eq
  obtain ⟨k, _, hrot⟩ := simpleCycle_is_rotate_of_mem W hout hc₁.1.1 hc₂.1.1 he₁ he₂
  exact eq_of_isMinStart_of_rotate W hc₁.2 hc₂.2 hrot

lemma canonCore_wrapEdge_eq_of_share_edge {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {p₁ p₂ s₁ s₂ : List Alph} {c₁ c₂ : List (List Alph × RuleIdx × List Alph)}
    (hc₁ : W.IsCanonCore c₁) (hc₂ : W.IsCanonCore c₂)
    {e : List Alph × RuleIdx × List Alph}
    (he₁ : e ∈ c₁.map (wrapEdge p₁ s₁)) (he₂ : e ∈ c₂.map (wrapEdge p₂ s₂)) :
    p₁ = p₂ ∧ s₁ = s₂ ∧ c₁ = c₂ := by
  have hs₁ : W.IsSimpleCycle (c₁.map (wrapEdge p₁ s₁)) :=
    (isSimpleCycle_map_wrapEdge_iff W p₁ s₁ c₁).mpr hc₁.1.1
  have hs₂ : W.IsSimpleCycle (c₂.map (wrapEdge p₂ s₂)) :=
    (isSimpleCycle_map_wrapEdge_iff W p₂ s₂ c₂).mpr hc₂.1.1
  obtain ⟨k, _, hrot⟩ := simpleCycle_is_rotate_of_mem W hout hs₁ hs₂ he₁ he₂
  rw [← List.map_rotate] at hrot
  obtain ⟨hp, hs, hcr⟩ :=
    core_wrapEdge_unique W (isCoreCycle_rotate hc₁.1 k) hc₂.1 hrot
  exact ⟨hp, hs, eq_of_isMinStart_of_rotate W hc₁.2 hc₂.2 hcr⟩

def edgeTapeLen {Alph RuleIdx : Type*} (e : List Alph × RuleIdx × List Alph) : ℕ :=
  e.1.length + 1 + e.2.2.length

lemma edgeTapeLen_source {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    (W.source e).left.length + (W.source e).right.length = edgeTapeLen e := by
  simp only [WeightedRewriteSystem.source, edgeTapeLen]
  cases (W.lhs e.2.1).markerRight <;> simp; omega

lemma edgeTapeLen_target {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    (W.target e).left.length + (W.target e).right.length = edgeTapeLen e := by
  simp only [WeightedRewriteSystem.target, edgeTapeLen]
  cases (W.rhs e.2.1).markerRight <;> simp; omega

lemma edgeTapeLen_const_of_isCycle {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) :
    ∀ e ∈ c, edgeTapeLen e = edgeTapeLen (c.head hc.1) := by
  have hlink := (isCycle_getElem_pub hc).1
  have hstep : ∀ t (ht : t < c.length),
      edgeTapeLen c[t] = edgeTapeLen (c[0]'(List.length_pos_of_ne_nil hc.1)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht_lt : t < c.length := by omega
      have h1 : edgeTapeLen c[t] = edgeTapeLen c[t + 1] := by
        rw [← edgeTapeLen_target W c[t], ← edgeTapeLen_source W c[t + 1], hlink t ht]
      exact h1.symm.trans (ih ht_lt)
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
  rw [List.head_eq_getElem hc.1]
  exact hstep t ht

def coreTapeLen {Alph RuleIdx : Type*} (c : List (List Alph × RuleIdx × List Alph)) : ℕ :=
  (c.head?.map edgeTapeLen).getD 0

lemma coreTapeLen_pos_of_isCycle {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) :
    0 < coreTapeLen c := by
  rcases c with _ | ⟨e, l⟩
  · exact absurd rfl hc.1
  · simp [coreTapeLen, edgeTapeLen]

lemma edgeTapeLen_eq_coreTapeLen {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c)
    {e : List Alph × RuleIdx × List Alph} (he : e ∈ c) :
    edgeTapeLen e = coreTapeLen c := by
  rw [edgeTapeLen_const_of_isCycle hc e he]
  rcases c with _ | ⟨e₀, l⟩
  · exact absurd rfl hc.1
  · simp [coreTapeLen]

lemma coreTapeLen_rotate {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) (k : ℕ) :
    coreTapeLen (c.rotate k) = coreTapeLen c := by
  have hc_rot := isCycle_rotate hc k
  have hmem : (c.rotate k).head hc_rot.1 ∈ c := by
    rw [← List.mem_rotate]
    exact List.head_mem hc_rot.1
  rw [← edgeTapeLen_eq_coreTapeLen hc_rot (List.head_mem hc_rot.1),
    edgeTapeLen_eq_coreTapeLen hc hmem]

private lemma list_eq_of_getElem?_eq_of_le {α : Type*} {l₁ l₂ : List α} {N : ℕ}
    (h1 : l₁.length ≤ N) (h2 : l₂.length ≤ N)
    (heq : ∀ i : Fin N, l₁[i.1]? = l₂[i.1]?) : l₁ = l₂ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · exact heq ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

lemma finite_canonCoreCycles_of_deg {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    Set.Finite { c : List (List Alph × RuleIdx × List Alph) |
      W.IsCanonCore c ∧ coreTapeLen c + 1 = d } := by
  let EdgeBound := { e : List Alph × RuleIdx × List Alph // e.1.length ≤ d ∧ e.2.2.length ≤ d }
  let fEdge : EdgeBound → (Fin d → Option Alph) × RuleIdx × (Fin d → Option Alph) :=
    fun ⟨⟨u, ρ, v⟩, _, _⟩ => (fun i => u[i.1]?, ρ, fun i => v[i.1]?)
  have hfEdge_inj : Function.Injective fEdge := by
    rintro ⟨⟨u₁, ρ₁, v₁⟩, hu₁, hv₁⟩ ⟨⟨u₂, ρ₂, v₂⟩, hu₂, hv₂⟩ h
    simp only [fEdge, Prod.mk.injEq] at h
    rcases h with ⟨hu, rfl, hv⟩
    have hu_eq := list_eq_of_getElem?_eq_of_le hu₁ hu₂ (congrFun hu)
    have hv_eq := list_eq_of_getElem?_eq_of_le hv₁ hv₂ (congrFun hv)
    exact Subtype.ext (Prod.ext hu_eq (Prod.ext rfl hv_eq))
  have hFinEB : Finite EdgeBound := Finite.of_injective fEdge hfEdge_inj
  let instF : Fintype EdgeBound := Fintype.ofFinite EdgeBound
  let N := @Fintype.card EdgeBound instF
  let gList : { c : List (List Alph × RuleIdx × List Alph) //
      W.IsCanonCore c ∧ coreTapeLen c + 1 = d } → (Fin N → Option EdgeBound) :=
    fun ⟨c, hc, hd⟩ i =>
      if hi : i.1 < c.length then
        some ⟨c[i.1], by
          have hlen := edgeTapeLen_eq_coreTapeLen hc.1.1.1 (List.getElem_mem hi)
          rw [edgeTapeLen] at hlen
          omega⟩
      else none
  have hgList_inj : Function.Injective gList := by
    rintro ⟨c₁, hc₁, hd₁⟩ ⟨c₂, hc₂, hd₂⟩ h
    have hnod₁ : c₁.Nodup := List.Nodup.of_map W.source hc₁.1.1.2
    have hnod₂ : c₂.Nodup := List.Nodup.of_map W.source hc₂.1.1.2
    have hmem₁ : ∀ e ∈ c₁, e.1.length ≤ d ∧ e.2.2.length ≤ d := fun e he => by
      have hlen := edgeTapeLen_eq_coreTapeLen hc₁.1.1.1 he
      rw [edgeTapeLen] at hlen; omega
    have hmem₂ : ∀ e ∈ c₂, e.1.length ≤ d ∧ e.2.2.length ≤ d := fun e he => by
      have hlen := edgeTapeLen_eq_coreTapeLen hc₂.1.1.1 he
      rw [edgeTapeLen] at hlen; omega
    have hlen₁ : c₁.length ≤ N := by
      let f_emb : Fin c₁.length → EdgeBound := fun i => ⟨c₁[i.1], hmem₁ _ (List.getElem_mem i.2)⟩
      have hinj : Function.Injective f_emb := fun i j hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff hnod₁).mp (congrArg Subtype.val hij))
      simpa [N] using @Fintype.card_le_of_injective _ _ _ instF f_emb hinj
    have hlen₂ : c₂.length ≤ N := by
      let f_emb : Fin c₂.length → EdgeBound := fun i => ⟨c₂[i.1], hmem₂ _ (List.getElem_mem i.2)⟩
      have hinj : Function.Injective f_emb := fun i j hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff hnod₂).mp (congrArg Subtype.val hij))
      simpa [N] using @Fintype.card_le_of_injective _ _ _ instF f_emb hinj
    apply Subtype.ext
    refine list_eq_of_getElem?_eq_of_le hlen₁ hlen₂ fun i => ?_
    have hi := congrFun h i
    dsimp only [gList] at hi
    by_cases h1 : i.1 < c₁.length <;> by_cases h2 : i.1 < c₂.length
    · rw [dite_eq_left h1, dite_eq_left h2] at hi
      have heq_e : c₁[i.1] = c₂[i.1] := congrArg Subtype.val (Option.some.inj hi)
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, heq_e]
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h1),
        List.getElem?_eq_none (Nat.le_of_not_lt h2)]
  have hFinSet : Finite ({ c : List (List Alph × RuleIdx × List Alph) |
      W.IsCanonCore c ∧ coreTapeLen c + 1 = d } : Set _) :=
    Finite.of_injective (fun c => gList ⟨c.1, c.2⟩)
      (fun a b h => Subtype.ext (congrArg Subtype.val (hgList_inj h)))
  exact @Set.toFinite _ _ hFinSet

noncomputable def coreCycleCoeff {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) : ℕ :=
  ∑ c ∈ (finite_canonCoreCycles_of_deg W d).toFinset,
    Module.finrank K (coreEigenspace W c)

noncomputable def coreCycleSeries {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) : PowerSeries ℚ :=
  PowerSeries.mk (fun d => (coreCycleCoeff W d : ℚ))

@[simp]
lemma coeff_coreCycleSeries {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    PowerSeries.coeff d (coreCycleSeries W) = (coreCycleCoeff W d : ℚ) := by
  simp [coreCycleSeries]

lemma coreCycleCoeff_zero {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    coreCycleCoeff W 0 = 0 := by
  unfold coreCycleCoeff
  apply Finset.sum_eq_zero
  intro c hc
  rw [Set.Finite.mem_toFinset] at hc
  exfalso
  have hpos := coreTapeLen_pos_of_isCycle hc.1.1.1.1
  have h0 := hc.2
  omega

lemma coreCycleCoeff_one {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    coreCycleCoeff W 1 = 0 := by
  unfold coreCycleCoeff
  apply Finset.sum_eq_zero
  intro c hc
  rw [Set.Finite.mem_toFinset] at hc
  exfalso
  have hpos := coreTapeLen_pos_of_isCycle hc.1.1.1.1
  have h1 := hc.2
  omega

end CoreCycles

/-! ### 3. Presentation Lower Bound & Finite Presentability Equivalence -/

section PresentationLowerBound
open scoped Classical Matrix

noncomputable def evalEdgeCoeff {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e₀ : List Alph × RuleIdx × List Alph) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₗ[K] (Fin r → K) where
  toFun x j := coeff (edgeToWord e₀ j) x
  map_add' x y := by ext j; exact coeff_add (edgeToWord e₀ j) x y
  map_smul' a x := by ext j; exact coeff_smul (edgeToWord e₀ j) a x

lemma evalEdgeCoeff_cycleElement_self {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    (v : Fin r → K) :
    evalEdgeCoeff (c[0]'(List.length_pos_of_ne_nil hc.1.1)) (cycleElement W c v) = v := by
  ext j
  change coeff (edgeToWord (c[0]'(List.length_pos_of_ne_nil hc.1.1)) j) (cycleElement W c v) = v j
  rw [coeff_edgeToWord_cycleElement, cycleFinsupp_getElem_zero W hc v]

lemma evalEdgeCoeff_cycleElement_of_mem_simple {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₀ c : List (List Alph × RuleIdx × List Alph)}
    (hc₀ : W.IsSimpleCycle c₀) (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : v ∈ coreEigenspace W c)
    (e₀ : List Alph × RuleIdx × List Alph) (he₀ : e₀ = c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1)) :
    evalEdgeCoeff e₀ (cycleElement W c v) ∈ coreEigenspace W c₀ := by
  by_cases hmem : e₀ ∈ c
  · obtain ⟨k, _, hrot⟩ := simpleCycle_is_rotate_of_mem W hout hc hc₀ hmem
      (he₀ ▸ List.getElem_mem (List.length_pos_of_ne_nil hc₀.1.1))
    let v' := rotateEigenspaceEquiv W c k ⟨v, hv⟩
    have hv'_mem : v'.1 ∈ coreEigenspace W c₀ := hrot ▸ v'.2
    have hce : cycleElement W c v = cycleElement W c₀ v'.1 := by
      rw [← hrot]
      exact (cycleElement_rotate W hc k hv).symm
    rw [hce, he₀, evalEdgeCoeff_cycleElement_self W hc₀ v'.1]
    exact hv'_mem
  · have h0 : evalEdgeCoeff (K := K) e₀ (cycleElement W c v) = 0 := by
      ext j
      change coeff (edgeToWord e₀ j) (cycleElement W c v) = 0
      rw [coeff_edgeToWord_cycleElement, cycleFinsupp_eq_zero_of_not_mem W c v hmem]
      rfl
    rw [h0]
    exact Submodule.zero_mem _

lemma evalEdgeCoeff_mem_coreEigenspace_of_oneMarkerKer {K Alph Z RuleIdx : Type*} [Field K]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₀ : List (List Alph × RuleIdx × List Alph)} (hc₀ : W.IsSimpleCycle c₀)
    {x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))} (hx : x ∈ oneMarkerKer W) :
    evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1)) x ∈ coreEigenspace W c₀ := by
  rw [mem_oneMarkerKer_iff] at hx
  obtain ⟨L, hL_prop, _, rfl⟩ := oneMarker_decomp_cycles W hout hx.1 hx.2
  have hsum : ∀ xs : List (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
      evalEdgeCoeff (K := K) (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1)) xs.sum =
        (xs.map (evalEdgeCoeff (K := K) (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1)))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih => simp [ih]
  rw [hsum]
  have hlist_mem : ∀ xs : List (Fin r → K),
      (∀ z ∈ xs, z ∈ coreEigenspace W c₀) → xs.sum ∈ coreEigenspace W c₀ := by
    intro xs hxs
    induction xs with
    | nil => exact Submodule.zero_mem _
    | cons a as ih =>
      rw [List.sum_cons]
      exact Submodule.add_mem _ (hxs a List.mem_cons_self)
        (ih fun z hz => hxs z (List.mem_cons_of_mem a hz))
  refine hlist_mem _ fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
  rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
  exact evalEdgeCoeff_cycleElement_of_mem_simple W hout hc₀ (hL_prop p hp).1
    ((mem_coreEigenspace_iff W p.1 p.2).mpr (hL_prop p hp).2.2) _ rfl

lemma evalEdgeCoeff_wrap_eq_zero_of_ne_nil {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₀ : List (List Alph × RuleIdx × List Alph)} (hc₀ : W.IsCoreCycle c₀)
    (p s : List Alph) (hps : p ≠ [] ∨ s ≠ [])
    {x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))} (hx : x ∈ oneMarkerKer W) :
    evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1))
      (embedTapeA (evalWord p) * x * embedTapeA (evalWord s)) = 0 := by
  rw [mem_oneMarkerKer_iff] at hx
  obtain ⟨L, hL_prop, _, rfl⟩ := oneMarker_decomp_cycles W hout hx.1 hx.2
  have hmul : ∀ L₀ : List (Σ _ : List (List Alph × RuleIdx × List Alph), (Fin r → K)),
      embedTapeA (evalWord p) * (L₀.map (fun q => cycleElement W q.1 q.2)).sum *
        embedTapeA (evalWord s) =
      (L₀.map (fun q =>
        embedTapeA (evalWord p) * cycleElement W q.1 q.2 * embedTapeA (evalWord s))).sum := by
    intro L₀
    induction L₀ with
    | nil => simp
    | cons q L₀ ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, ih]
  rw [hmul, map_list_sum]
  apply List.sum_eq_zero
  intro y hy
  rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
  rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
  have hq_simp := (hL_prop q hq).1
  have hq_ker : q.2 ∈ coreEigenspace W q.1 :=
    (mem_coreEigenspace_iff W q.1 q.2).mpr (hL_prop q hq).2.2
  rw [← cycleElement_map_wrapEdge W p s hq_simp hq_ker]
  have hnot : c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1) ∉ q.1.map (wrapEdge p s) := by
    intro hmem
    have hwrap_simp : W.IsSimpleCycle (q.1.map (wrapEdge p s)) :=
      (isSimpleCycle_map_wrapEdge_iff W p s q.1).mpr hq_simp
    obtain ⟨k, _, hrot⟩ := simpleCycle_is_rotate_of_mem W hout hc₀.1 hwrap_simp
      (List.getElem_mem (List.length_pos_of_ne_nil hc₀.1.1.1)) hmem
    rcases hps with hp | hs
    · rcases hc₀.2.1 with ⟨eL, heL, heL_nil⟩
      have heL_rot : eL ∈ q.1.map (wrapEdge p s) := by
        rw [← hrot, List.mem_rotate]; exact heL
      rcases List.mem_map.mp heL_rot with ⟨e', _, he_eq⟩
      have h1 := congrArg (fun e : List Alph × RuleIdx × List Alph => e.1) he_eq
      simp only [wrapEdge] at h1
      have : p ++ e'.1 = [] := h1.trans heL_nil
      exact hp (List.append_eq_nil_iff.mp this).1
    · rcases hc₀.2.2 with ⟨eR, heR, heR_nil⟩
      have heR_rot : eR ∈ q.1.map (wrapEdge p s) := by
        rw [← hrot, List.mem_rotate]; exact heR
      rcases List.mem_map.mp heR_rot with ⟨e', _, he_eq⟩
      have h2 := congrArg (fun e : List Alph × RuleIdx × List Alph => e.2.2) he_eq
      simp only [wrapEdge] at h2
      have : e'.2.2 ++ s = [] := h2.trans heR_nil
      exact hs (List.append_eq_nil_iff.mp this).2
  ext j
  change coeff (edgeToWord (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1)) j)
      (cycleElement W (q.1.map (wrapEdge p s)) q.2) = 0
  rw [coeff_edgeToWord_cycleElement, cycleFinsupp_eq_zero_of_not_mem W _ _ hnot]
  rfl

private lemma split_nil_of_freeAlgebra {K Alph : Type*} [Field K] (s : FreeAlgebra K Alph) :
    s = algebraMap K _ (coeff [] s) +
      ∑ w ∈ (toMA s).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
        (toMA s).coeff w • evalWord (FreeMonoid.toList w) := by
  conv_lhs => rw [← sum_coeff_evalWord s]
  rw [← Finset.sum_filter_add_sum_filter_not (toMA s).coeff.support
    (fun w => FreeMonoid.toList w = [])]
  congr 1
  by_cases hmem : (1 : FreeMonoid Alph) ∈ (toMA s).coeff.support
  · have hfilt : (toMA s).coeff.support.filter (fun w => FreeMonoid.toList w = []) = {1} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hw⟩
        exact FreeMonoid.toListEquiv.injective (hw.trans FreeMonoid.toList_one.symm)
      · rintro rfl; exact ⟨hmem, FreeMonoid.toList_one⟩
    rw [hfilt, Finset.sum_singleton, FreeMonoid.toList_one, evalWord_nil,
      Algebra.algebraMap_eq_smul_one]
    rfl
  · have hfilt : (toMA s).coeff.support.filter (fun w => FreeMonoid.toList w = []) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hw h1
      have hw1 : w = 1 := FreeMonoid.toListEquiv.injective (h1.trans FreeMonoid.toList_one.symm)
      exact hmem (hw1 ▸ hw)
    have h0 : coeff ([] : List Alph) s = 0 := by
      simpa [coeff] using Finsupp.notMem_support_iff.mp hmem
    rw [hfilt, Finset.sum_empty, h0, map_zero]

lemma evalEdgeCoeff_embed_wrap_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {c₀ : List (List Alph × RuleIdx × List Alph)} (hc₀ : W.IsCoreCycle c₀)
    (s₁ s₂ : FreeAlgebra K Alph)
    {x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))} (hx : x ∈ oneMarkerKer W) :
    evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1))
      (embedTapeA s₁ * x * embedTapeA s₂) =
      (coeff [] s₁ * coeff [] s₂) •
        evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1)) x := by
  let s₁' : FreeAlgebra K Alph :=
    ∑ w ∈ (toMA s₁).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
      (toMA s₁).coeff w • evalWord (K := K) (FreeMonoid.toList w)
  let s₂' : FreeAlgebra K Alph :=
    ∑ w ∈ (toMA s₂).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
      (toMA s₂).coeff w • evalWord (K := K) (FreeMonoid.toList w)
  have hexp : embedTapeA (RuleIdx := RuleIdx) (r := r) s₁ * x * embedTapeA s₂ =
      (coeff [] s₁ * coeff [] s₂) • x +
      (coeff [] s₁ • (x * embedTapeA s₂') + coeff [] s₂ • (embedTapeA s₁' * x) +
        embedTapeA s₁' * x * embedTapeA s₂') := by
    conv_lhs => rw [split_nil_of_freeAlgebra s₁, split_nil_of_freeAlgebra s₂]
    simp only [map_add, AlgHom.commutes]
    change (algebraMap K _ (coeff [] s₁) + embedTapeA s₁') * x *
        (algebraMap K _ (coeff [] s₂) + embedTapeA s₂') =
      (coeff [] s₁ * coeff [] s₂) • x +
        (coeff [] s₁ • (x * embedTapeA s₂') + coeff [] s₂ • (embedTapeA s₁' * x) +
          embedTapeA s₁' * x * embedTapeA s₂')
    simp only [add_mul, mul_add]
    simp only [← Algebra.commutes (coeff [] s₂)]
    simp only [← Algebra.smul_def, smul_mul_assoc, smul_smul]
    rw [mul_comm (coeff [] s₂) (coeff [] s₁)]
    abel
  rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul]
  have h1 : evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1)) (x * embedTapeA s₂') = 0 := by
    have hx1 : x * embedTapeA s₂' =
        ∑ w ∈ (toMA s₂).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
          (toMA s₂).coeff w • (embedTapeA (evalWord (K := K) ([] : List Alph)) * x *
            embedTapeA (evalWord (FreeMonoid.toList w))) := by
      simp only [s₂', map_sum, map_smul, Finset.mul_sum, mul_smul_comm, evalWord_nil, map_one, one_mul]
    rw [hx1, map_sum]
    apply Finset.sum_eq_zero
    intro w hw
    rw [map_smul, evalEdgeCoeff_wrap_eq_zero_of_ne_nil W hout hc₀ [] (FreeMonoid.toList w)
      (Or.inr (Finset.mem_filter.mp hw).2) hx, smul_zero]
  have h2 : evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1)) (embedTapeA s₁' * x) = 0 := by
    have hx2 : embedTapeA s₁' * x =
        ∑ w ∈ (toMA s₁).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
          (toMA s₁).coeff w • (embedTapeA (evalWord (FreeMonoid.toList w)) * x *
            embedTapeA (evalWord (K := K) ([] : List Alph))) := by
      simp only [s₁', map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, evalWord_nil, map_one, mul_one]
    rw [hx2, map_sum]
    apply Finset.sum_eq_zero
    intro w hw
    rw [map_smul, evalEdgeCoeff_wrap_eq_zero_of_ne_nil W hout hc₀ (FreeMonoid.toList w) []
      (Or.inl (Finset.mem_filter.mp hw).2) hx, smul_zero]
  have h3 : evalEdgeCoeff (c₀[0]'(List.length_pos_of_ne_nil hc₀.1.1.1))
      (embedTapeA s₁' * x * embedTapeA s₂') = 0 := by
    have hx3 : embedTapeA s₁' * x * embedTapeA s₂' =
        ∑ w₁ ∈ (toMA s₁).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
        ∑ w₂ ∈ (toMA s₂).coeff.support.filter (fun w => FreeMonoid.toList w ≠ []),
          ((toMA s₁).coeff w₁ * (toMA s₂).coeff w₂) •
            (embedTapeA (evalWord (FreeMonoid.toList w₁)) * x * embedTapeA (evalWord (FreeMonoid.toList w₂))) := by
      simp only [s₁', s₂', map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [mul_smul_comm, smul_smul]
    rw [hx3, map_sum]
    apply Finset.sum_eq_zero
    intro w₁ hw₁
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro w₂ _
    rw [map_smul, evalEdgeCoeff_wrap_eq_zero_of_ne_nil W hout hc₀ (FreeMonoid.toList w₁)
      (FreeMonoid.toList w₂) (Or.inl (Finset.mem_filter.mp hw₁).2) hx, smul_zero]
  rw [h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero, add_zero]

private lemma markerPartA_one_mul_left_of_eval_zero {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (a x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) (hx0 : W.evalHom x = 0) :
    markerPartA 1 (a * x) = markerPartA 0 a * markerPartA 1 x := by
  have hx_m0 : markerPartA 0 x = 0 := by
    have he0 : W.evalHom (markerPartA 0 x) = 0 := by
      rw [← markerPartB_evalHom, hx0, map_zero]
    obtain ⟨s, hs⟩ := exists_embedTapeA_of_markerPartA_zero (gradeProj_idem markerDegA 0 x)
    change embedTapeA s = markerPartA 0 x at hs
    rw [← hs, evalHom_embedTapeA] at he0
    have hs0 : s = 0 := embedTapeB_injective (he0.trans (map_zero _).symm)
    rw [← hs, hs0, map_zero]
  have ha_sum := sum_gradeProj (deg := markerDegA) inrCount_le_length a
  have hx_sum := sum_gradeProj (deg := markerDegA) inrCount_le_length x
  have hmul : a * x =
      ∑ i ∈ Finset.range (polyDeg a + 1),
      ∑ j ∈ Finset.range (polyDeg x + 1),
        markerPartA i a * markerPartA j x := by
    conv_lhs => rw [← ha_sum, ← hx_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hmul, map_sum]
  have hterm : ∀ i ∈ Finset.range (polyDeg a + 1),
      markerPartA 1 (∑ j ∈ Finset.range (polyDeg x + 1), markerPartA i a * markerPartA j x) =
      if i = 0 then markerPartA 0 a * markerPartA 1 x else 0 := by
    intro i _
    rw [map_sum]
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl]
      by_cases h1 : 1 ∈ Finset.range (polyDeg x + 1)
      · rw [Finset.sum_eq_single 1]
        · exact gradeProj_eq_self_of_forall (forall_of_gradeProj_eq_self
            (markerPartA_mul_of_add (Nat.zero_add 1) (gradeProj_idem _ _ _) (gradeProj_idem _ _ _)))
        · intro j _ hj1
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · rw [hx_m0, mul_zero, map_zero]
          · have hmul_j : markerPartA (0 + j) (markerPartA 0 a * markerPartA j x) =
                markerPartA 0 a * markerPartA j x :=
              markerPartA_mul_of_add rfl (gradeProj_idem markerDegA 0 a) (gradeProj_idem markerDegA j x)
            rw [← hmul_j]
            exact gradeProj_gradeProj_ne markerDegA (by omega) _
        · intro hnot; exact absurd h1 hnot
      · have hdeg0 : polyDeg x = 0 := by
          have := Finset.mem_range.not.mp h1
          omega
        have hx_m1 : markerPartA 1 x = 0 := by
          apply ext_coeff
          intro w
          rw [markerPartA, coeff_gradeProj, coeff_zero]
          split_ifs with hw
          · apply coeff_eq_zero_of_polyDeg_lt
            have hle := inrCount_le_length w
            change inrCount w = 1 at hw
            omega
          · rfl
        rw [hx_m1, mul_zero]
        apply Finset.sum_eq_zero
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [hx_m0, mul_zero, map_zero]
        · exact absurd (Finset.mem_range.mp hj) (by omega)
    · rw [ite_eq_right hi0]
      apply Finset.sum_eq_zero
      intro j _
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hx_m0, mul_zero, map_zero]
      · have hmul_ij : markerPartA (i + j) (markerPartA i a * markerPartA j x) =
            markerPartA i a * markerPartA j x :=
          markerPartA_mul_of_add rfl (gradeProj_idem markerDegA i a) (gradeProj_idem markerDegA j x)
        rw [← hmul_ij]
        exact gradeProj_gradeProj_ne markerDegA (show (1 : ℕ) ≠ i + j by omega) _
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma markerPartA_one_mul_right_of_eval_zero {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (x b : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) (hx0 : W.evalHom x = 0) :
    markerPartA 1 (x * b) = markerPartA 1 x * markerPartA 0 b := by
  have hx_m0 : markerPartA 0 x = 0 := by
    have he0 : W.evalHom (markerPartA 0 x) = 0 := by
      rw [← markerPartB_evalHom, hx0, map_zero]
    obtain ⟨s, hs⟩ := exists_embedTapeA_of_markerPartA_zero (gradeProj_idem markerDegA 0 x)
    change embedTapeA s = markerPartA 0 x at hs
    rw [← hs, evalHom_embedTapeA] at he0
    have hs0 : s = 0 := embedTapeB_injective (he0.trans (map_zero _).symm)
    rw [← hs, hs0, map_zero]
  have hx_sum := sum_gradeProj (deg := markerDegA) inrCount_le_length x
  have hb_sum := sum_gradeProj (deg := markerDegA) inrCount_le_length b
  have hmul : x * b =
      ∑ i ∈ Finset.range (polyDeg x + 1),
      ∑ j ∈ Finset.range (polyDeg b + 1),
        markerPartA i x * markerPartA j b := by
    conv_lhs => rw [← hx_sum, ← hb_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hmul, map_sum]
  have hterm : ∀ i ∈ Finset.range (polyDeg x + 1),
      markerPartA 1 (∑ j ∈ Finset.range (polyDeg b + 1), markerPartA i x * markerPartA j b) =
      if i = 1 then markerPartA 1 x * markerPartA 0 b else 0 := by
    intro i _
    rw [map_sum]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [hx_m0]
    · by_cases hi1 : i = 1
      · subst hi1
        rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · exact gradeProj_eq_self_of_forall (forall_of_gradeProj_eq_self
            (markerPartA_mul_of_add (Nat.add_zero 1) (gradeProj_idem _ _ _) (gradeProj_idem _ _ _)))
        · intro j _ hj0
          have hmul_j : markerPartA (1 + j) (markerPartA 1 x * markerPartA j b) =
              markerPartA 1 x * markerPartA j b :=
            markerPartA_mul_of_add rfl (gradeProj_idem markerDegA 1 x) (gradeProj_idem markerDegA j b)
          rw [← hmul_j]
          exact gradeProj_gradeProj_ne markerDegA (by omega) _
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
      · rw [ite_eq_right hi1]
        apply Finset.sum_eq_zero
        intro j _
        have hmul_ij : markerPartA (i + j) (markerPartA i x * markerPartA j b) =
            markerPartA i x * markerPartA j b :=
          markerPartA_mul_of_add rfl (gradeProj_idem markerDegA i x) (gradeProj_idem markerDegA j b)
        rw [← hmul_ij]
        exact gradeProj_gradeProj_ne markerDegA (by omega) _
  rw [Finset.sum_congr rfl hterm]
  by_cases h1 : 1 ∈ Finset.range (polyDeg x + 1)
  · simp [h1]
  · have hdeg0 : polyDeg x = 0 := by
      have := Finset.mem_range.not.mp h1
      omega
    have hx_m1 : markerPartA 1 x = 0 := by
      apply ext_coeff
      intro w
      rw [markerPartA, coeff_gradeProj, coeff_zero]
      split_ifs with hw
      · apply coeff_eq_zero_of_polyDeg_lt
        have hle := inrCount_le_length w
        change inrCount w = 1 at hw
        omega
      · rfl
    simp [hx_m1]

private lemma finrank_pi_submodule_le_card_range {K ι : Type*} [Field K] [Fintype ι] {r : ℕ}
    (M : Submodule K (ι → Fin r → K)) {α : Type*} [Fintype α]
    (g : α → (ι → Fin r → K)) (h : M ≤ Submodule.span K (Set.range g)) :
    Module.finrank K M ≤ Fintype.card α :=
  (Submodule.finrank_mono h).trans (finrank_range_le_card g)

theorem weighted_cycle_relation_lower_bound
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ} (hr : 0 < r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    (S₀ : Finset (List (List Alph × RuleIdx × List Alph)))
    (hS₀ : ∀ c ∈ S₀, W.IsCoreCycle c)
    (hdisj : (S₀ : Set (List (List Alph × RuleIdx × List Alph))).Pairwise fun c₁ c₂ =>
      Disjoint (c₁.map W.source).toFinset (c₂.map W.source).toFinset)
    (G : Finset (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))))
    (hG : TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _)) :
    (∑ c ∈ S₀, Module.finrank K
      (LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1))))) ≤ G.card := by
  let _ := hr
  let Φ : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₗ[K] (∀ c : S₀, Fin r → K) :=
    LinearMap.pi fun c =>
      evalEdgeCoeff (c.1[0]'(List.length_pos_of_ne_nil (hS₀ c.1 c.2).1.1.1))
  let M : Submodule K (∀ c : S₀, Fin r → K) :=
    Submodule.pi Set.univ fun c => coreEigenspace W c.1
  let g_vec : G → (∀ c : S₀, Fin r → K) := fun g => Φ (markerPartA 1 g.1)
  have hM_le : M ≤ Submodule.span K (Set.range g_vec) := by
    intro v hv
    let x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
      ∑ c : S₀, cycleElement W c.1 (v c)
    have hx_ker : x ∈ oneMarkerKer W := by
      refine Submodule.sum_mem _ fun c _ => ?_
      exact cycleElement_mem_oneMarkerKer W (hS₀ c.1 c.2).1
        ((mem_coreEigenspace_iff W c.1 (v c)).mp (hv c (Set.mem_univ c)))
    have hx_Φ : Φ x = v := by
      ext c j
      dsimp only [Φ, x]
      rw [LinearMap.pi_apply, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single c]
      · rw [evalEdgeCoeff_cycleElement_self W (hS₀ c.1 c.2).1 (v c)]
      · intro c' _ hne
        have hnot : c.1[0]'(List.length_pos_of_ne_nil (hS₀ c.1 c.2).1.1.1) ∉ c'.1 := by
          intro hmem
          have hdisj' : Disjoint (c.1.map W.source).toFinset (c'.1.map W.source).toFinset :=
            hdisj c.2 c'.2 (fun h => hne (Subtype.ext h.symm))
          rw [Finset.disjoint_left] at hdisj'
          exact hdisj'
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩))
        change (evalEdgeCoeff _ (cycleElement W c'.1 (v c'))) j = 0
        change coeff (edgeToWord (c.1[0]'(List.length_pos_of_ne_nil (hS₀ c.1 c.2).1.1.1)) j)
          (cycleElement W c'.1 (v c')) = 0
        rw [coeff_edgeToWord_cycleElement, cycleFinsupp_eq_zero_of_not_mem W c'.1 (v c') hnot]
        rfl
      · intro hnot; exact absurd (Finset.mem_univ c) hnot
    have hx_span : x ∈ TwoSidedIdeal.span (G : Set _) := by
      rw [← hG, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ((mem_oneMarkerKer_iff W x).mp hx_ker).2
    have hind : ∀ (z : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
        z ∈ TwoSidedIdeal.span (G : Set _) →
        Φ (markerPartA 1 z) ∈ Submodule.span K (Set.range g_vec) := by
      intro z hz
      induction hz using TwoSidedIdeal.span_induction with
      | mem g hg => exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
      | zero => simp
      | add _ _ _ _ ih1 ih2 =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ih1 ih2
      | neg _ _ ih =>
        rw [map_neg, map_neg]
        exact Submodule.neg_mem _ ih
      | left_absorb a y hy ih =>
        have hy_eval : W.evalHom y = 0 := by
          have hy_ker : y ∈ TwoSidedIdeal.ker W.evalHom.toRingHom := hG ▸ hy
          rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hy_ker
        have hy_one : markerPartA 1 y ∈ oneMarkerKer W :=
          (mem_oneMarkerKer_iff W _).mpr
            ⟨gradeProj_idem markerDegA 1 y, by rw [← markerPartB_evalHom, hy_eval, map_zero]⟩
        obtain ⟨s₁, hs₁⟩ := exists_embedTapeA_of_markerPartA_zero (gradeProj_idem markerDegA 0 a)
        have hs₁' : markerPartA 0 a = embedTapeA s₁ := hs₁.symm
        rw [markerPartA_one_mul_left_of_eval_zero W a y hy_eval, hs₁']
        have hcoeff_smul : Φ (embedTapeA s₁ * markerPartA 1 y) =
            coeff [] s₁ • Φ (markerPartA 1 y) := by
          ext c j
          dsimp only [Φ]
          rw [LinearMap.pi_apply, Pi.smul_apply, LinearMap.pi_apply]
          have hwrap1 : embedTapeA s₁ * markerPartA 1 y =
              embedTapeA s₁ * markerPartA 1 y *
                embedTapeA (evalWord (K := K) ([] : List Alph)) := by
            simp [evalWord_nil]
          rw [hwrap1, evalEdgeCoeff_embed_wrap_eq W hout (hS₀ c.1 c.2) s₁ (evalWord []) hy_one]
          simp [evalWord_nil, coeff_one]
        rw [hcoeff_smul]
        exact Submodule.smul_mem _ _ ih
      | right_absorb b y hy ih =>
        have hy_eval : W.evalHom y = 0 := by
          have hy_ker : y ∈ TwoSidedIdeal.ker W.evalHom.toRingHom := hG ▸ hy
          rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hy_ker
        have hy_one : markerPartA 1 y ∈ oneMarkerKer W :=
          (mem_oneMarkerKer_iff W _).mpr
            ⟨gradeProj_idem markerDegA 1 y, by rw [← markerPartB_evalHom, hy_eval, map_zero]⟩
        obtain ⟨s₂, hs₂⟩ := exists_embedTapeA_of_markerPartA_zero (gradeProj_idem markerDegA 0 b)
        have hs₂' : markerPartA 0 b = embedTapeA s₂ := hs₂.symm
        rw [markerPartA_one_mul_right_of_eval_zero W y b hy_eval, hs₂']
        have hcoeff_smul : Φ (markerPartA 1 y * embedTapeA s₂) =
            coeff [] s₂ • Φ (markerPartA 1 y) := by
          ext c j
          dsimp only [Φ]
          rw [LinearMap.pi_apply, Pi.smul_apply, LinearMap.pi_apply]
          have hwrap1 : markerPartA 1 y * embedTapeA s₂ =
              embedTapeA (evalWord (K := K) ([] : List Alph)) * markerPartA 1 y *
                embedTapeA s₂ := by
            simp [evalWord_nil]
          rw [hwrap1, evalEdgeCoeff_embed_wrap_eq W hout (hS₀ c.1 c.2) (evalWord []) s₂ hy_one]
          simp [evalWord_nil, coeff_one]
        rw [hcoeff_smul]
        exact Submodule.smul_mem _ _ ih
    have hxm1 : markerPartA 1 x = x := ((mem_oneMarkerKer_iff W x).mp hx_ker).1
    have hres := hind x hx_span
    rwa [hxm1, hx_Φ] at hres
  have hfin_M : Module.finrank K M ≤ G.card := by
    have hle := finrank_pi_submodule_le_card_range M g_vec hM_le
    simpa [Fintype.card_coe] using hle
  have hM_finrank : Module.finrank K M =
      ∑ c ∈ S₀, Module.finrank K
        (LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1)))) := by
    have ePi : M ≃ₗ[K] (∀ c : S₀, coreEigenspace W c.1) :=
      { toFun := fun v c => ⟨v.1 c, v.2 c (Set.mem_univ c)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨fun c => (v c).1, fun c _ => (v c).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ePi.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort S₀ (fun c => Module.finrank K (coreEigenspace W c))
  omega

private lemma cycleElement_linearCombination_mem {K Alph Z RuleIdx ι : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    (b : ι → coreEigenspace W c) (coeff_fn : ι → K) (S : Finset ι) :
    (∑ i ∈ S, coeff_fn i • (b i).1) ∈ coreEigenspace W c ∧
      cycleElement W c (∑ i ∈ S, coeff_fn i • (b i).1) =
        ∑ i ∈ S, coeff_fn i • cycleElement W c (b i).1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Submodule.zero_mem _, ?_⟩
    simp only [Finset.sum_empty]
    have h0_mem : (0 : Fin r → K) ∈ coreEigenspace W c := Submodule.zero_mem _
    have hadd := cycleElement_add_core W hc h0_mem h0_mem
    rw [add_zero] at hadd
    have hsub := congrArg (fun z => z - cycleElement W c (0 : Fin r → K)) hadd
    simpa using hsub.symm
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi_mem : coeff_fn i • (b i).1 ∈ coreEigenspace W c := Submodule.smul_mem _ _ (b i).2
    refine ⟨Submodule.add_mem _ hi_mem ih.1, ?_⟩
    rw [cycleElement_add_core W hc hi_mem ih.1,
      cycleElement_smul_core W hc (coeff_fn i) (b i).2, ih.2]

noncomputable def canonCoreBasisFinset {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c₀ : List (List Alph × RuleIdx × List Alph)) :
    Finset (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
  Finset.univ.image fun i : Fin (Module.finrank K (coreEigenspace W c₀)) =>
    cycleElement W c₀ ((Module.finBasis K (coreEigenspace W c₀)) i).1

theorem weighted_fp_iff_finite_nonzero_cycles
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ} (hr : 0 < r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne) :
    IsFinitelyPresentedAlg K W.subalgebra ↔
      Set.Finite { c : List (List Alph × RuleIdx × List Alph) |
        W.IsCoreCycle c ∧
        (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0 } := by
  let f : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₐ[K] W.subalgebra :=
    W.evalHom.codRestrict W.subalgebra fun x => by
      rw [← evalHom_range_eq_subalgebra W]
      exact AlgHom.mem_range_self W.evalHom x
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← evalHom_range_eq_subalgebra W] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have hker_eq : TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.ker W.evalHom.toRingHom := by
    ext x
    simp only [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f]
    exact Subtype.ext_iff
  rw [fp_iff_ker_fg_of_surjective f hf_surj, hker_eq]
  let CoreDetZero : Set (List (List Alph × RuleIdx × List Alph)) :=
    { c | W.IsCoreCycle c ∧ (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0 }
  let CanonDetZero : Set (List (List Alph × RuleIdx × List Alph)) :=
    { c | W.IsCanonCore c ∧ (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0 }
  constructor
  · rintro ⟨G, hG⟩
    have hCanon_fin : CanonDetZero.Finite := by
      by_contra hinf
      obtain ⟨S₀, hS₀_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (G.card + 1)
      have hS₀_core : ∀ c ∈ S₀, W.IsCoreCycle c := fun c hc => (hS₀_sub hc).1.1
      have hS₀_disj : (S₀ : Set (List (List Alph × RuleIdx × List Alph))).Pairwise fun c₁ c₂ =>
          Disjoint (c₁.map W.source).toFinset (c₂.map W.source).toFinset := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Finset.disjoint_left]
        intro cfg hcfg1 hcfg2
        rw [List.mem_toFinset, List.mem_map] at hcfg1 hcfg2
        rcases hcfg1 with ⟨e₁, he₁, rfl⟩
        rcases hcfg2 with ⟨e₂, he₂, heq⟩
        exact hne (canonCore_eq_of_mem_source W hout (hS₀_sub hc₁).1 (hS₀_sub hc₂).1
          he₁ he₂ heq.symm)
      have hlb := weighted_cycle_relation_lower_bound hr W hout S₀ hS₀_core hS₀_disj G hG
      have hsum_ge : S₀.card ≤
          ∑ c ∈ S₀, Module.finrank K
            (LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1)))) := by
        calc
          S₀.card = ∑ _c ∈ S₀, 1 := by simp
          _ ≤ ∑ c ∈ S₀, Module.finrank K
              (LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1)))) := by
              refine Finset.sum_le_sum fun c hc => ?_
              exact (det_sub_cycleProduct_eq_zero_iff_finrank_pos W c).mp (hS₀_sub hc).2
      omega
    have hsub : CoreDetZero ⊆ ⋃ c₀ ∈ CanonDetZero, Set.range (fun k : Fin c₀.length => c₀.rotate k.1) := by
      intro c ⟨hc_core, hc_det⟩
      obtain ⟨k, _, hk_min⟩ := exists_rotate_isMinStart W hc_core.1
      let c₀ := c.rotate k
      have hc₀_canon : W.IsCanonCore c₀ := ⟨isCoreCycle_rotate hc_core k, hk_min⟩
      have hc₀_det : (1 - W.cycleProduct (c₀.map fun e => e.2.1)).det = 0 := by
        rw [det_sub_cycleProduct_eq_zero_iff_finrank_pos, finrank_coreEigenspace_rotate,
          ← det_sub_cycleProduct_eq_zero_iff_finrank_pos]
        exact hc_det
      have hc₀_len : c₀.length = c.length := List.length_rotate _ _
      have hpos : 0 < c.length := List.length_pos_of_ne_nil hc_core.1.1.1
      refine Set.mem_iUnion₂.mpr ⟨c₀, ⟨hc₀_canon, hc₀_det⟩,
        ⟨(c.length - k) % c₀.length, Nat.mod_lt _ (hc₀_len ▸ hpos)⟩, ?_⟩
      dsimp only [c₀]
      rw [List.rotate_mod, List.rotate_rotate]
      have hsum : k + (c.length - k) = c.length := by omega
      rw [hsum, List.rotate_length]
    exact (hCanon_fin.biUnion fun c₀ _ => Set.finite_range _).subset hsub
  · intro hCore_fin
    have hCanon_fin : CanonDetZero.Finite :=
      hCore_fin.subset fun c ⟨hc, hd⟩ => ⟨hc.1, hd⟩
    obtain ⟨G, hG_def⟩ : ∃ G : Finset (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
        G = hCanon_fin.toFinset.biUnion (canonCoreBasisFinset W) := ⟨_, rfl⟩
    refine ⟨G, le_antisymm ?_ ?_⟩
    · rw [ker_eval_eq_span_oneMarker W, TwoSidedIdeal.span_le]
      rintro x ⟨hx1, hx0⟩
      obtain ⟨L, hL_prop, _, rfl⟩ := oneMarker_decomp_cycles W hout hx1 hx0
      have hL_mem : ∀ y ∈ L.map (fun p => cycleElement W p.1 p.2),
          y ∈ TwoSidedIdeal.span (G : Set _) := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨⟨c_orig, v_orig⟩, hp, rfl⟩
        have hc_simp := (hL_prop _ hp).1
        have hv_ne := (hL_prop _ hp).2.1
        have hv_ker : v_orig ∈ coreEigenspace W c_orig :=
          (mem_coreEigenspace_iff W c_orig v_orig).mpr (hL_prop _ hp).2.2
        obtain ⟨pref, suff, c_core, hc_core, hc_eq⟩ :=
          exists_coreCycle_of_isSimpleCycle W hc_simp
        dsimp only at hc_eq
        obtain ⟨k, _, hk_min⟩ := exists_rotate_isMinStart W hc_core.1
        let c₀ := c_core.rotate k
        have hc₀_canon : W.IsCanonCore c₀ := ⟨isCoreCycle_rotate hc_core k, hk_min⟩
        have hv_core : v_orig ∈ coreEigenspace W c_core := by
          rw [mem_coreEigenspace_iff]
          have := (mem_coreEigenspace_iff W c_orig v_orig).mp hv_ker
          rwa [hc_eq, cycleRules_map_wrapEdge] at this
        let v₀ := rotateEigenspaceEquiv W c_core k ⟨v_orig, hv_core⟩
        have hv₀_ne : v₀.1 ≠ 0 := by
          intro h0
          apply hv_ne
          have h0' : rotateEigenspaceEquiv W c_core k ⟨v_orig, hv_core⟩ = 0 := Subtype.ext h0
          exact congrArg Subtype.val ((rotateEigenspaceEquiv W c_core k).map_eq_zero_iff.mp h0')
        have hc₀_det : (1 - W.cycleProduct (c₀.map fun e => e.2.1)).det = 0 :=
          (det_sub_cycleProduct_eq_zero_iff_finrank_pos W c₀).mpr
            (Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
              ⟨v₀, fun h => hv₀_ne (congrArg Subtype.val h)⟩))
        have hc₀_mem : c₀ ∈ hCanon_fin.toFinset := hCanon_fin.mem_toFinset.mpr ⟨hc₀_canon, hc₀_det⟩
        let b := Module.finBasis K (coreEigenspace W c₀)
        have hv₀_sum : v₀.1 = ∑ i, b.repr v₀ i • (b i).1 := by
          have hrep := congrArg Subtype.val (b.sum_repr v₀)
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrep
          exact hrep.symm
        have hlin_univ := cycleElement_linearCombination_mem W hc₀_canon.1.1
          (fun i => b i) (fun i => b.repr v₀ i) Finset.univ
        have hce_sum : cycleElement W c₀ v₀.1 ∈ TwoSidedIdeal.span (G : Set _) := by
          rw [hv₀_sum, hlin_univ.2]
          refine twoSidedIdeal_sum_mem _ _ _ fun i _ => ?_
          rw [Algebra.smul_def]
          refine TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ?_)
          rw [Finset.mem_coe, hG_def]
          refine Finset.mem_biUnion.mpr ⟨c₀, hc₀_mem, ?_⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hce_eq : cycleElement W c_orig v_orig =
            embedTapeA (evalWord pref) * cycleElement W c₀ v₀.1 * embedTapeA (evalWord suff) := by
          rw [hc_eq, cycleElement_map_wrapEdge W pref suff hc_core.1 hv_core,
            cycleElement_rotate W hc_core.1 k hv_core]
        rw [hce_eq]
        exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hce_sum)
      clear hL_prop
      have hlist_sum_mem : ∀ ys : List (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
          (∀ y ∈ ys, y ∈ TwoSidedIdeal.span (G : Set _)) →
          ys.sum ∈ TwoSidedIdeal.span (G : Set _) := by
        intro ys hys
        induction ys with
        | nil => exact TwoSidedIdeal.zero_mem _
        | cons y ys ih =>
          rw [List.sum_cons]
          exact TwoSidedIdeal.add_mem _ (hys y List.mem_cons_self)
            (ih fun z hz => hys z (List.mem_cons_of_mem y hz))
      exact hlist_sum_mem _ hL_mem
    · rw [TwoSidedIdeal.span_le]
      intro y hy
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.mem_coe, hG_def] at hy
      rcases Finset.mem_biUnion.mp hy with ⟨c₀, hc₀, hy_b⟩
      simp only [canonCoreBasisFinset, Finset.mem_image, Finset.mem_univ, true_and] at hy_b
      rcases hy_b with ⟨i, rfl⟩
      have hc₀_simp := (hCanon_fin.mem_toFinset.mp hc₀).1.1.1
      have hi_mem := (Module.finBasis K (coreEigenspace W c₀) i).2
      exact evalHom_cycleElement_eq_zero W hc₀_simp ((mem_coreEigenspace_iff W c₀ _).mp hi_mem)

/-- The core basis relations generate the kernel even when there are infinitely many cores. -/
theorem weighted_cycle_canonical_relations
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne) :
    TwoSidedIdeal.ker W.evalHom.toRingHom =
      TwoSidedIdeal.span { g | ∃ c, W.IsCanonCore c ∧ g ∈ canonCoreBasisFinset W c } := by
  let G : Set (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
    { g | ∃ c, W.IsCanonCore c ∧ g ∈ canonCoreBasisFinset W c }
  change TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span G
  apply le_antisymm
  · rw [ker_eval_eq_span_oneMarker W, TwoSidedIdeal.span_le]
    rintro x ⟨hx1, hx0⟩
    obtain ⟨L, hL_prop, _, rfl⟩ := oneMarker_decomp_cycles W hout hx1 hx0
    have hL_mem : ∀ y ∈ L.map (fun p => cycleElement W p.1 p.2),
        y ∈ TwoSidedIdeal.span (G : Set _) := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨c_orig, v_orig⟩, hp, rfl⟩
      have hc_simp := (hL_prop _ hp).1
      have hv_ne := (hL_prop _ hp).2.1
      have hv_ker : v_orig ∈ coreEigenspace W c_orig :=
        (mem_coreEigenspace_iff W c_orig v_orig).mpr (hL_prop _ hp).2.2
      obtain ⟨pref, suff, c_core, hc_core, hc_eq⟩ :=
        exists_coreCycle_of_isSimpleCycle W hc_simp
      dsimp only at hc_eq
      obtain ⟨k, _, hk_min⟩ := exists_rotate_isMinStart W hc_core.1
      let c₀ := c_core.rotate k
      have hc₀_canon : W.IsCanonCore c₀ := ⟨isCoreCycle_rotate hc_core k, hk_min⟩
      have hv_core : v_orig ∈ coreEigenspace W c_core := by
        rw [mem_coreEigenspace_iff]
        have := (mem_coreEigenspace_iff W c_orig v_orig).mp hv_ker
        rwa [hc_eq, cycleRules_map_wrapEdge] at this
      let v₀ := rotateEigenspaceEquiv W c_core k ⟨v_orig, hv_core⟩
      have hv₀_ne : v₀.1 ≠ 0 := by
        intro h0
        apply hv_ne
        have h0' : rotateEigenspaceEquiv W c_core k ⟨v_orig, hv_core⟩ = 0 := Subtype.ext h0
        exact congrArg Subtype.val ((rotateEigenspaceEquiv W c_core k).map_eq_zero_iff.mp h0')
      let b := Module.finBasis K (coreEigenspace W c₀)
      have hv₀_sum : v₀.1 = ∑ i, b.repr v₀ i • (b i).1 := by
        have hrep := congrArg Subtype.val (b.sum_repr v₀)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrep
        exact hrep.symm
      have hlin_univ := cycleElement_linearCombination_mem W hc₀_canon.1.1
        (fun i => b i) (fun i => b.repr v₀ i) Finset.univ
      have hce_sum : cycleElement W c₀ v₀.1 ∈ TwoSidedIdeal.span (G : Set _) := by
        rw [hv₀_sum, hlin_univ.2]
        refine twoSidedIdeal_sum_mem _ _ _ fun i _ => ?_
        rw [Algebra.smul_def]
        refine TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ?_)
        refine ⟨c₀, hc₀_canon, ?_⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hce_eq : cycleElement W c_orig v_orig =
          embedTapeA (evalWord pref) * cycleElement W c₀ v₀.1 * embedTapeA (evalWord suff) := by
        rw [hc_eq, cycleElement_map_wrapEdge W pref suff hc_core.1 hv_core,
          cycleElement_rotate W hc_core.1 k hv_core]
      rw [hce_eq]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hce_sum)
    clear hL_prop
    have hlist_sum_mem : ∀ ys : List (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
        (∀ y ∈ ys, y ∈ TwoSidedIdeal.span (G : Set _)) →
        ys.sum ∈ TwoSidedIdeal.span (G : Set _) := by
      intro ys hys
      induction ys with
      | nil => exact TwoSidedIdeal.zero_mem _
      | cons y ys ih =>
        rw [List.sum_cons]
        exact TwoSidedIdeal.add_mem _ (hys y List.mem_cons_self)
          (ih fun z hz => hys z (List.mem_cons_of_mem y hz))
    exact hlist_sum_mem _ hL_mem
  · rw [TwoSidedIdeal.span_le]
    intro y hy
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases hy with ⟨c₀, hc₀, hy_b⟩
    simp only [canonCoreBasisFinset, Finset.mem_image, Finset.mem_univ, true_and] at hy_b
    rcases hy_b with ⟨i, rfl⟩
    have hc₀_simp := hc₀.1.1
    have hi_mem := (Module.finBasis K (coreEigenspace W c₀) i).2
    exact evalHom_cycleElement_eq_zero W hc₀_simp ((mem_coreEigenspace_iff W c₀ _).mp hi_mem)

theorem weighted_cycle_minimal_relations_realization
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ} (hr : 0 < r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    (S₀ : Finset (List (List Alph × RuleIdx × List Alph)))
    (hS₀ : ∀ c, c ∈ S₀ ↔
      W.IsCanonCore c ∧ (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0) :
    ∃ G : Finset (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
      TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) ∧
      G.card = ∑ c ∈ S₀, Module.finrank K
        (LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1)))) := by
  let _ := hr
  let G : Finset (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
    S₀.biUnion (canonCoreBasisFinset W)
  have hG_ker : TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) := by
    rw [weighted_cycle_canonical_relations W hout]
    congr 1
    ext g
    constructor
    · rintro ⟨c₀, hc₀, hg⟩
      have hdet : (1 - W.cycleProduct (c₀.map fun e => e.2.1)).det = 0 := by
        obtain ⟨i, -, _⟩ := Finset.mem_image.mp hg
        exact (det_sub_cycleProduct_eq_zero_iff_finrank_pos W c₀).mpr (Nat.one_le_of_lt i.isLt)
      exact Finset.mem_biUnion.mpr ⟨c₀, (hS₀ c₀).mpr ⟨hc₀, hdet⟩, hg⟩
    · intro hg
      obtain ⟨c₀, hc₀, hg⟩ := Finset.mem_biUnion.mp hg
      exact ⟨c₀, ((hS₀ c₀).mp hc₀).1, hg⟩
  have hdisj : (S₀ : Set (List (List Alph × RuleIdx × List Alph))).PairwiseDisjoint
      (canonCoreBasisFinset W) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (canonCoreBasisFinset W c₁) (canonCoreBasisFinset W c₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [canonCoreBasisFinset, Finset.mem_image, Finset.mem_univ, true_and] at hy₁ hy₂
    rcases hy₁ with ⟨i₁, rfl⟩
    rcases hy₂ with ⟨i₂, heq⟩
    have hc₁_canon := ((hS₀ c₁).mp hc₁).1
    have hc₂_canon := ((hS₀ c₂).mp hc₂).1
    have hpos₁ : 0 < c₁.length := List.length_pos_of_ne_nil hc₁_canon.1.1.1.1
    let e₁ := c₁[0]'hpos₁
    have he₁_not_mem : e₁ ∉ c₂ := by
      intro hmem
      exact hne (canonCore_eq_of_mem_source W hout hc₁_canon hc₂_canon
        (List.getElem_mem hpos₁) hmem rfl)
    have hcoeff1 : evalEdgeCoeff e₁ (cycleElement W c₁ ((Module.finBasis K (coreEigenspace W c₁)) i₁).1) =
        ((Module.finBasis K (coreEigenspace W c₁)) i₁).1 :=
      evalEdgeCoeff_cycleElement_self W hc₁_canon.1.1 _
    have hcoeff2 : evalEdgeCoeff e₁ (cycleElement W c₂ ((Module.finBasis K (coreEigenspace W c₂)) i₂).1) = 0 := by
      ext j
      change coeff (edgeToWord e₁ j) _ = 0
      rw [coeff_edgeToWord_cycleElement, cycleFinsupp_eq_zero_of_not_mem W c₂ _ he₁_not_mem]
      rfl
    have hzero : ((Module.finBasis K (coreEigenspace W c₁)) i₁).1 = 0 := by
      calc
        ((Module.finBasis K (coreEigenspace W c₁)) i₁).1
            = evalEdgeCoeff e₁ (cycleElement W c₁ ((Module.finBasis K (coreEigenspace W c₁)) i₁).1) :=
              hcoeff1.symm
        _ = evalEdgeCoeff e₁ (cycleElement W c₂ ((Module.finBasis K (coreEigenspace W c₂)) i₂).1) := by
              rw [heq]
        _ = 0 := hcoeff2
    exact (Module.finBasis K (coreEigenspace W c₁)).ne_zero i₁ (Subtype.ext hzero)
  have hcard_each : ∀ c ∈ S₀,
      (canonCoreBasisFinset W c).card = Module.finrank K (coreEigenspace W c) := by
    intro c hc
    have hc_canon := ((hS₀ c).mp hc).1
    rw [canonCoreBasisFinset, Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      have hcoef := congrArg
        (evalEdgeCoeff (c[0]'(List.length_pos_of_ne_nil hc_canon.1.1.1.1))) heq
      rw [evalEdgeCoeff_cycleElement_self W hc_canon.1.1,
        evalEdgeCoeff_cycleElement_self W hc_canon.1.1] at hcoef
      exact (Module.finBasis K (coreEigenspace W c)).injective (Subtype.ext hcoef)
  refine ⟨G, hG_ker, ?_⟩
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c hc => hcard_each c hc

end PresentationLowerBound

/-! ### 4. Bigraded Right-`S`-Basis & Reciprocal Hilbert Series (Proposition 5) -/

section ReciprocalHilbertSeries
open scoped Classical

private lemma forall_len_of_homogPart_eq_self {K X : Type*} [CommSemiring K] {n : ℕ}
    {f : FreeAlgebra K X} (hf : homogPart n f = f) :
    ∀ w : List X, coeff w f ≠ 0 → w.length = n := by
  rw [homogPart_eq_gradeProj] at hf
  exact forall_of_gradeProj_eq_self hf

private lemma homogPart_idem {K X : Type*} [CommSemiring K] (n : ℕ) (f : FreeAlgebra K X) :
    homogPart n (homogPart n f) = homogPart n f := by
  simp_rw [homogPart_eq_gradeProj]
  exact gradeProj_idem List.length n f

private lemma homogPart_mul_of_add {K X : Type*} [CommSemiring K] {a b c : ℕ}
    {f g : FreeAlgebra K X} (hc : a + b = c)
    (hf : homogPart a f = f) (hg : homogPart b g = g) :
    homogPart c (f * g) = f * g := by
  simp_rw [homogPart_eq_gradeProj] at hf hg ⊢
  subst hc
  exact gradeProj_mul_of_add (fun _ _ => List.length_append) hf hg

private lemma homogPart_homogPart_ne {K X : Type*} [CommSemiring K] {m n : ℕ} (h : m ≠ n)
    (f : FreeAlgebra K X) : homogPart m (homogPart n f) = 0 := by
  simp_rw [homogPart_eq_gradeProj]
  exact gradeProj_gradeProj_ne List.length h f

private lemma markerPartB_homogPart {K Alph Z : Type*} [CommSemiring K] {r : ℕ}
    (k n : ℕ) (z : FreeAlgebra K (Alph ⊕ (Z × Fin r))) :
    markerPartB k (homogPart n z) = if k ≤ n then tapePartB (n - k) (markerPartB k z) else 0 := by
  apply ext_coeff
  intro w
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    change coeff w (gradeProj markerDegB k (homogPart n z)) =
      coeff w (gradeProj tapeLenB (n - k) (gradeProj markerDegB k z))
    rw [coeff_gradeProj, coeff_homogPart, coeff_gradeProj, coeff_gradeProj]
    have hlen := inrCount_add_inlCount w
    change markerDegB w + tapeLenB w = w.length at hlen
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ite_eq_right hkn, coeff_zero]
    change coeff w (gradeProj markerDegB k (homogPart n z)) = 0
    rw [coeff_gradeProj, coeff_homogPart]
    split_ifs with h1 h2
    · exfalso
      have hle := inrCount_le_length w
      change markerDegB w ≤ w.length at hle
      omega
    · rfl
    · rfl

private lemma homogPart_markerPartB_comm {K Alph Z : Type*} [CommSemiring K] {r : ℕ}
    (k n : ℕ) (z : FreeAlgebra K (Alph ⊕ (Z × Fin r))) :
    homogPart n (markerPartB k z) = markerPartB k (homogPart n z) := by
  apply ext_coeff
  intro w
  change coeff w (homogPart n (gradeProj markerDegB k z)) =
    coeff w (gradeProj markerDegB k (homogPart n z))
  rw [coeff_homogPart, coeff_gradeProj, coeff_gradeProj, coeff_homogPart]
  by_cases h1 : w.length = n <;> by_cases h2 : markerDegB w = k <;> simp [h1, h2]

private lemma markerPartB_homogPart_mem_subalgebra {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ)
    {y : FreeAlgebra K (Alph ⊕ (Z × Fin r))} (hy : y ∈ W.subalgebra) :
    markerPartB k (homogPart n y) ∈ W.subalgebra := by
  have hy_eval : y ∈ W.evalHom.range := by
    rw [evalHom_range_eq_subalgebra W]; exact hy
  rcases hy_eval with ⟨x, hx⟩
  change W.evalHom x = y at hx
  rw [← hx, markerPartB_homogPart]
  split_ifs with hkn
  · rw [markerPartB_evalHom, tapePartB_evalHom, ← evalHom_range_eq_subalgebra W]
    exact ⟨homogPart (n - k) (markerPartA k x), rfl⟩
  · exact Subalgebra.zero_mem _

private lemma homogPart_mem_subalgebra {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ)
    {y : FreeAlgebra K (Alph ⊕ (Z × Fin r))} (hy : y ∈ W.subalgebra) :
    homogPart n y ∈ W.subalgebra := by
  rw [← sum_gradeProj (deg := markerDegB) inrCount_le_length (homogPart n y)]
  exact Subalgebra.sum_mem _ fun k _ => markerPartB_homogPart_mem_subalgebra W k n hy

noncomputable def bigradedSubmodule {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ) :
    Submodule K (FreeAlgebra K (Alph ⊕ (Z × Fin r))) where
  carrier := { y | y ∈ W.subalgebra ∧ markerPartB k y = y ∧ homogPart n y = y }
  zero_mem' := ⟨Subalgebra.zero_mem _, map_zero _, homogPart_zero n⟩
  add_mem' ha hb := ⟨Subalgebra.add_mem _ ha.1 hb.1,
    by rw [map_add, ha.2.1, hb.2.1], by rw [homogPart_add, ha.2.2, hb.2.2]⟩
  smul_mem' c a ha := ⟨Subalgebra.smul_mem _ ha.1 c,
    by rw [map_smul, ha.2.1], by rw [homogPart_smul, ha.2.2]⟩

private lemma mem_bigradedSubmodule_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ)
    (y : FreeAlgebra K (Alph ⊕ (Z × Fin r))) :
    y ∈ bigradedSubmodule W k n ↔
      y ∈ W.subalgebra ∧ markerPartB k y = y ∧ homogPart n y = y := Iff.rfl

private instance bigradedSubmodule_finiteDimensional {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ) :
    FiniteDimensional K (bigradedSubmodule W k n) := by
  let f : bigradedSubmodule W k n →ₗ[K] ((Fin n → Alph ⊕ (Z × Fin r)) → K) :=
    { toFun := fun y g => coeff (List.ofFn g) y.1
      map_add' := fun a b => funext fun g => coeff_add _ _ _
      map_smul' := fun c a => funext fun g => coeff_smul _ _ _ }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    apply ext_coeff
    intro w
    rw [Submodule.coe_zero, coeff_zero]
    by_cases hw : w.length = n
    · have h1 := congrFun hy (fun i => w[i.1]'(by rw [hw]; exact i.2))
      change coeff (List.ofFn (fun i : Fin n => w[i.1]'(by rw [hw]; exact i.2))) y.1 = 0 at h1
      have hof : List.ofFn (fun i : Fin n => w[i.1]'(by rw [hw]; exact i.2)) = w := by
        apply List.ext_getElem <;> simp [hw]
      rwa [hof] at h1
    · by_contra hnz
      exact hw (forall_len_of_homogPart_eq_self y.2.2.2 w hnz)
  exact Module.Finite.of_injective f hinj

private lemma bigradedSubmodule_eq_bot_of_lt {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) {k n : ℕ} (h : n < k) :
    bigradedSubmodule W k n = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have h1 : markerPartB k y = y := hy.2.1
  have h2 : homogPart n y = y := hy.2.2
  rw [← h1, ← h2, markerPartB_homogPart, ite_eq_right (Nat.not_le_of_lt h)]

private noncomputable def homogSubmoduleEquivPiBigraded {K Alph Z RuleIdx : Type*} [Field K]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) :
    homogSubmodule W.subalgebra n ≃ₗ[K]
      ((k : Fin (n + 1)) → bigradedSubmodule W k.1 n) where
  toFun y k := ⟨markerPartB k.1 y.1.1,
    ⟨by have hy_h : homogPart n y.1.1 = y.1.1 :=
          homogPart_eq_self_of_forall_len ((mem_homogSubmodule_iff _ _ _).mp y.2)
        rw [← hy_h]
        exact markerPartB_homogPart_mem_subalgebra W k.1 n y.1.2,
     gradeProj_idem markerDegB k.1 y.1.1,
     by have hy_h : homogPart n y.1.1 = y.1.1 :=
          homogPart_eq_self_of_forall_len ((mem_homogSubmodule_iff _ _ _).mp y.2)
        calc
          homogPart n (markerPartB k.1 y.1.1) = markerPartB k.1 (homogPart n y.1.1) :=
            homogPart_markerPartB_comm _ _ _
          _ = markerPartB k.1 y.1.1 := by rw [hy_h]⟩⟩
  map_add' y₁ y₂ := by ext k; simp [map_add]
  map_smul' c y := by ext k; simp [map_smul]
  invFun f := ⟨⟨∑ k : Fin (n + 1), (f k).1,
      Subalgebra.sum_mem _ fun k _ => (f k).2.1⟩, by
    rw [mem_homogSubmodule_iff]
    refine forall_len_of_homogPart_eq_self ?_
    simp only [homogPart_sum]
    exact Finset.sum_congr rfl fun k _ => (f k).2.2.2⟩
  left_inv y := by
    ext
    have hy_h : homogPart n y.1.1 = y.1.1 :=
      homogPart_eq_self_of_forall_len ((mem_homogSubmodule_iff _ _ _).mp y.2)
    have hsum := sum_gradeProj (deg := markerDegB) inrCount_le_length y.1.1
    change ∑ k ∈ Finset.range (polyDeg y.1.1 + 1), markerPartB k y.1.1 = y.1.1 at hsum
    have hvanish : ∀ k : ℕ, n < k → markerPartB k y.1.1 = 0 := fun k hk => by
      rw [← hy_h, markerPartB_homogPart, ite_eq_right (Nat.not_le_of_lt hk)]
    have hvanish_deg : ∀ k : ℕ, polyDeg y.1.1 < k → markerPartB k y.1.1 = 0 := fun k hk => by
      apply ext_coeff
      intro w
      change coeff w (gradeProj markerDegB k y.1.1) = coeff w 0
      rw [coeff_gradeProj, coeff_zero]
      split_ifs with hmk
      · apply coeff_eq_zero_of_polyDeg_lt
        have := inrCount_le_length w
        change markerDegB w ≤ w.length at this
        omega
      · rfl
    have heq_sum : ∑ k : Fin (n + 1), markerPartB k.1 y.1.1 =
        ∑ k ∈ Finset.range (n + 1), markerPartB k y.1.1 :=
      Fin.sum_univ_eq_sum_range (fun k => markerPartB k y.1.1) (n + 1)
    change ∑ k : Fin (n + 1), markerPartB k.1 y.1.1 = y.1.1
    rw [heq_sum]
    let M := max (n + 1) (polyDeg y.1.1 + 1)
    have h1 : ∑ k ∈ Finset.range (n + 1), markerPartB k y.1.1 =
        ∑ k ∈ Finset.range M, markerPartB k y.1.1 := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k hk hnot => ?_
      rw [Finset.mem_range] at hk hnot
      exact hvanish k (by omega)
    have h2 : ∑ k ∈ Finset.range (polyDeg y.1.1 + 1), markerPartB k y.1.1 =
        ∑ k ∈ Finset.range M, markerPartB k y.1.1 := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k hk hnot => ?_
      rw [Finset.mem_range] at hk hnot
      exact hvanish_deg k (by omega)
    rw [h1, ← h2, hsum]
  right_inv f := by
    ext k₀
    simp only [map_sum]
    rw [Finset.sum_eq_single k₀]
    · exact (f k₀).2.2.1
    · intro k _ hne
      rw [← (f k).2.2.1]
      exact gradeProj_gradeProj_ne markerDegB (fun h => hne (Fin.ext h.symm)) _
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot

noncomputable def bigradedDim {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ) : ℕ :=
  Module.finrank K (bigradedSubmodule W k n)

private lemma bigradedDim_eq_zero_of_lt {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph]
    [Fintype Z] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) {k n : ℕ} (h : n < k) :
    bigradedDim W k n = 0 := by
  unfold bigradedDim
  rw [bigradedSubmodule_eq_bot_of_lt W h]
  simp

private lemma hilbertCoeff_eq_sum_bigradedDim {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) :
    hilbertCoeff W.subalgebra n = ∑ k ∈ Finset.range (n + 1), bigradedDim W k n := by
  unfold hilbertCoeff
  rw [(homogSubmoduleEquivPiBigraded W n).finrank_eq, Module.finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun k => bigradedDim W k n) (n + 1)

noncomputable def Rseries {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (bigradedDim W k n : ℚ))

@[simp]
private lemma coeff_Rseries {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ) :
    PowerSeries.coeff n (Rseries W k) = (bigradedDim W k n : ℚ) := by
  simp [Rseries]

private lemma exists_embedTapeB_of_markerPartB_zero {K Alph Z : Type*} [CommSemiring K] {r : ℕ}
    {y : FreeAlgebra K (Alph ⊕ (Z × Fin r))}
    (hy : markerPartB 0 y = y) :
    ∃ s : FreeAlgebra K Alph, embedTapeB s = y := by
  have hword : ∀ w : List (Alph ⊕ (Z × Fin r)),
      inrCount w = 0 → ∃ u : List Alph, w = u.map Sum.inl := by
    intro w hw
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons a w ih =>
      cases a with
      | inl a =>
        obtain ⟨u, hu⟩ := ih hw
        exact ⟨a :: u, by simp [hu]⟩
      | inr b => simp at hw
  let s : FreeAlgebra K Alph :=
    ∑ w ∈ (toMA y).coeff.support,
      (toMA y).coeff w •
        evalWord ((FreeMonoid.toList w).filterMap
          (fun a => match a with | Sum.inl c => some c | Sum.inr _ => none))
  refine ⟨s, ?_⟩
  conv_rhs => rw [← sum_coeff_evalWord y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_smul, embedTapeB_evalWord]
  congr 1
  have hdeg0 : inrCount (FreeMonoid.toList w) = 0 :=
    forall_of_gradeProj_eq_self hy (FreeMonoid.toList w)
      (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
  obtain ⟨u, hu⟩ := hword (FreeMonoid.toList w) hdeg0
  rw [hu]
  congr 1
  induction u with
  | nil => rfl
  | cons a u ih => simp

private lemma homogPart_embedTapeB {K Alph Z : Type*} [CommSemiring K] {r : ℕ}
    (n : ℕ) (s : FreeAlgebra K Alph) :
    homogPart n (embedTapeB (Z := Z) (r := r) s) = embedTapeB (homogPart n s) := by
  conv_lhs => rw [← sum_coeff_evalWord s]
  conv_rhs => rw [← sum_coeff_evalWord s]
  simp only [map_sum, map_smul, homogPart_sum, homogPart_smul, embedTapeB_evalWord]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [homogPart_eq_gradeProj, homogPart_eq_gradeProj]
  by_cases hlen : (FreeMonoid.toList w).length = n
  · have h1 : gradeProj List.length n
        (evalWord (K := K) ((FreeMonoid.toList w).map (Sum.inl : Alph → Alph ⊕ Z × Fin r))) =
        evalWord ((FreeMonoid.toList w).map Sum.inl) := by
      apply gradeProj_eq_self_of_forall
      intro v hv
      rw [coeff_evalWord] at hv
      split_ifs at hv with heq
      · subst heq; simp [hlen]
      · exact absurd rfl hv
    have h2 : gradeProj List.length n (evalWord (K := K) (FreeMonoid.toList w)) =
        evalWord (FreeMonoid.toList w) := by
      apply gradeProj_eq_self_of_forall
      intro v hv
      rw [coeff_evalWord] at hv
      split_ifs at hv with heq
      · subst heq; exact hlen
      · exact absurd rfl hv
    rw [h1, h2, embedTapeB_evalWord]
  · have h1 : gradeProj List.length n
        (evalWord (K := K) ((FreeMonoid.toList w).map (Sum.inl : Alph → Alph ⊕ Z × Fin r))) = 0 := by
      apply ext_coeff
      intro v
      rw [coeff_gradeProj, coeff_evalWord, coeff_zero]
      split_ifs with hv heq
      · subst heq; simp at hv; exact absurd hv hlen
      · rfl
      · rfl
    have h2 : gradeProj List.length n (evalWord (K := K) (FreeMonoid.toList w)) = 0 := by
      apply ext_coeff
      intro v
      rw [coeff_gradeProj, coeff_evalWord, coeff_zero]
      split_ifs with hv heq
      · subst heq; exact absurd hv hlen
      · rfl
      · rfl
    rw [h1, h2, map_zero]

private noncomputable def tapeWordEquivFun {Alph : Type*} (n : ℕ) :
    (Fin n → Alph) ≃ { w : List Alph // w.length = n } where
  toFun g := ⟨List.ofFn g, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  left_inv g := funext fun i => by simp
  right_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun i h1 h2 => by simp)

private noncomputable def equivFunTapeBigradedZero {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) :
    ((Fin n → Alph) → K) ≃ₗ[K] bigradedSubmodule W 0 n where
  toFun f :=
    let s : FreeAlgebra K Alph := ∑ g : Fin n → Alph, f g • evalWord (List.ofFn g)
    ⟨embedTapeB s,
     ⟨by rw [← evalHom_range_eq_subalgebra W]
         exact ⟨embedTapeA s, evalHom_embedTapeA W s⟩,
      markerPartB_embedTapeB s,
      by rw [homogPart_embedTapeB]
         congr 1
         apply homogPart_eq_self_of_forall_len
         intro w hw
         rw [coeff_sum] at hw
         obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
         rw [coeff_smul, coeff_evalWord] at hg
         split_ifs at hg with heq
         · subst heq; exact List.length_ofFn
         · simp at hg⟩⟩
  map_add' f₁ f₂ := by
    ext1
    simp [add_smul, Finset.sum_add_distrib, map_add]
  map_smul' c f := by
    ext1
    simp [Finset.smul_sum, smul_smul, map_smul]
  invFun y g := coeff ((List.ofFn g).map (Sum.inl : Alph → Alph ⊕ Z × Fin r)) y.1
  left_inv f := by
    ext g
    dsimp only
    rw [map_sum, coeff_sum]
    rw [Finset.sum_eq_single g]
    · rw [map_smul, embedTapeB_evalWord, coeff_smul, coeff_evalWord, ite_eq_left rfl]
      simp
    · intro g' _ hne
      rw [map_smul, embedTapeB_evalWord, coeff_smul, coeff_evalWord, ite_eq_right]
      · simp
      · intro heq
        apply hne
        exact (tapeWordEquivFun n).injective
          (Subtype.ext (List.map_injective_iff.mpr Sum.inl_injective heq))
    · intro hnot; exact absurd (Finset.mem_univ g) hnot
  right_inv y := by
    ext1
    dsimp only
    obtain ⟨s, hs⟩ := exists_embedTapeB_of_markerPartB_zero y.2.2.1
    rw [← hs]
    have hs_hom : homogPart n s = s := by
      apply embedTapeB_injective
      rw [← homogPart_embedTapeB, hs]
      exact y.2.2.2
    congr 1
    have hmap : ∀ g : Fin n → Alph,
        coeff ((List.ofFn g).map (Sum.inl : Alph → Alph ⊕ Z × Fin r)) (embedTapeB s) =
          coeff (List.ofFn g) s := by
      intro g
      conv_lhs => rw [← sum_coeff_evalWord s, map_sum, coeff_sum]
      conv_rhs => rw [← sum_coeff_evalWord s, coeff_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, embedTapeB_evalWord, coeff_smul, coeff_smul, coeff_evalWord, coeff_evalWord]
      have hiff : (FreeMonoid.toList w).map (Sum.inl : Alph → Alph ⊕ Z × Fin r) =
          (List.ofFn g).map Sum.inl ↔ FreeMonoid.toList w = List.ofFn g :=
        (List.map_injective_iff.mpr Sum.inl_injective).eq_iff
      by_cases hA : FreeMonoid.toList w = List.ofFn g
      · rw [ite_eq_left hA, ite_eq_left (hiff.mpr hA)]
      · rw [ite_eq_right hA, ite_eq_right (mt hiff.mp hA)]
    have hsum_eq : (∑ g : Fin n → Alph,
        coeff ((List.ofFn g).map (Sum.inl : Alph → Alph ⊕ Z × Fin r)) (embedTapeB s) •
          evalWord (K := K) (List.ofFn g)) =
        ∑ g : Fin n → Alph, coeff (List.ofFn g) s • evalWord (K := K) (List.ofFn g) :=
      Finset.sum_congr rfl fun g _ => by rw [hmap g]
    rw [hsum_eq]
    apply ext_coeff
    intro w
    rw [coeff_sum]
    by_cases hlen : w.length = n
    · let g : Fin n → Alph := (tapeWordEquivFun n).symm ⟨w, hlen⟩
      have hg_eq : List.ofFn g = w :=
        congrArg Subtype.val ((tapeWordEquivFun n).apply_symm_apply ⟨w, hlen⟩)
      rw [Finset.sum_eq_single g]
      · rw [coeff_smul, coeff_evalWord, ite_eq_left hg_eq, hg_eq, mul_one]
      · intro g' _ hne
        rw [coeff_smul, coeff_evalWord, ite_eq_right, mul_zero]
        intro heq
        apply hne
        exact (tapeWordEquivFun n).injective (Subtype.ext (heq.trans hg_eq.symm))
      · intro hnot; exact absurd (Finset.mem_univ g) hnot
    · rw [← hs_hom, coeff_homogPart, ite_eq_right hlen]
      apply Finset.sum_eq_zero
      intro g _
      rw [coeff_smul, coeff_evalWord, ite_eq_right, mul_zero]
      intro heq; apply hlen; rw [← heq]; exact List.length_ofFn

private lemma bigradedDim_zero {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) :
    bigradedDim W 0 n = Fintype.card Alph ^ n := by
  unfold bigradedDim
  rw [← (equivFunTapeBigradedZero W n).finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_fin]

private lemma Rseries_zero_mul {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    Rseries W 0 * (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (Rseries W 0) *
        PowerSeries.coeff b (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) 0]
    simp [bigradedDim_zero]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (Rseries W 0) *
        PowerSeries.coeff b (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) (m + 1)]
    have hcoeff : ∀ b : ℕ,
        PowerSeries.coeff b (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) =
          if b = 0 then 1 else if b = 1 then -(Fintype.card Alph : ℚ) else 0 := by
      intro b
      rw [map_sub, PowerSeries.coeff_one]
      have hX : PowerSeries.coeff b ((Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) =
          if b = 1 then (Fintype.card Alph : ℚ) else 0 := by
        rw [← map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ) (Fintype.card Alph),
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        split_ifs <;> ring
      rw [hX]
      cases b with
      | zero => simp
      | succ b' =>
        cases b' with
        | zero => simp
        | succ b'' => simp
    simp_rw [hcoeff, coeff_Rseries, bigradedDim_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest0 :
        ∑ a ∈ Finset.range m,
          (↑(Fintype.card Alph ^ a) : ℚ) *
            (if m + 1 - a = 0 then 1 else if m + 1 - a = 1 then -(Fintype.card Alph : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have := Finset.mem_range.mp ha
      have h1 : m + 1 - a ≠ 0 := by omega
      have h2 : m + 1 - a ≠ 1 := by omega
      simp [h1, h2]
    rw [hrest0, zero_add]
    have hm1 : m + 1 - m = 1 := by omega
    have hm2 : m + 1 - (m + 1) = 0 := by omega
    rw [hm1, hm2, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl, ite_eq_left rfl, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m)]
    push_cast
    ring

private lemma tapePartB_zero_eval_of_markerOne {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))} (hx1 : markerPartA 1 x = x) :
    tapePartB 0 (W.evalHom x) = 0 := by
  have htape_ge : ∀ w : List (Alph ⊕ (Z × Fin r)),
      coeff w (W.evalHom x) ≠ 0 → 1 ≤ tapeLenB w := by
    intro w hw
    rw [← sum_coeff_evalWord x, map_sum, coeff_sum] at hw
    obtain ⟨w₀, hw₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [map_smul, coeff_smul] at hne
    have hnz := right_ne_zero_of_mul hne
    have hm1 := forall_of_gradeProj_eq_self hx1 (FreeMonoid.toList w₀)
      (by simpa [coeff] using Finsupp.mem_support_iff.mp hw₀)
    have hdeg_pos : 0 < inrCount (FreeMonoid.toList w₀) := by
      change 0 < markerDegA (FreeMonoid.toList w₀); omega
    rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hdeg_pos) with
      ⟨⟨u₀, b₀, r₀⟩, hsp⟩
    have hlist := (splitFirstInr_eq_some_iff _ _ _ _).mp hsp.symm
    have hmul : W.evalHom (evalWord (FreeMonoid.toList w₀)) =
        embedTapeB (evalWord u₀) * W.diffPoly b₀.1 b₀.2 * W.evalHom (evalWord r₀) := by
      rw [hlist, evalWord_append, evalWord_append, map_mul, map_mul, evalWord_singleton]
      congr 1; congr 1
      · rw [← embedTapeA_evalWord, evalHom_embedTapeA]
      · simp [WeightedRewriteSystem.evalHom]
    rw [hmul, coeff_mul] at hnz
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have h1 := left_ne_zero_of_mul hi
    rw [coeff_mul] at h1
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hdiff := right_ne_zero_of_mul hj
    have ht1 : tapeLenB ((w.take i).drop j) = 1 :=
      forall_of_gradeProj_eq_self (tapePartB_diffPoly W b₀.1 b₀.2) _ hdiff
    have hlen1 := congrArg tapeLenB (List.take_append_drop i w)
    have hlen2 := congrArg tapeLenB (List.take_append_drop j (w.take i))
    change inlCount (w.take i ++ w.drop i) = inlCount w at hlen1
    change inlCount ((w.take i).take j ++ (w.take i).drop j) = inlCount (w.take i) at hlen2
    rw [inlCount_append] at hlen1 hlen2
    change inlCount ((w.take i).drop j) = 1 at ht1
    change 1 ≤ inlCount w
    omega
  apply ext_coeff
  intro w
  rw [tapePartB, coeff_gradeProj, coeff_zero]
  split_ifs with hw
  · by_contra hnz
    have h1 := htape_ge w hnz
    change inlCount w = 0 at hw
    change 1 ≤ inlCount w at h1
    omega
  · rfl

private lemma bigradedDim_one_zero {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    bigradedDim W 1 0 = 0 :=
  bigradedDim_eq_zero_of_lt W Nat.zero_lt_one

private lemma bigradedDim_one_one {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    bigradedDim W 1 1 = 0 := by
  unfold bigradedDim
  have hbot : bigradedSubmodule W 1 1 = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have hy_eval : y ∈ W.evalHom.range := by
      rw [evalHom_range_eq_subalgebra W]; exact hy.1
    rcases hy_eval with ⟨x, hx⟩
    have h1 : markerPartB 1 y = y := hy.2.1
    have h2 : homogPart 1 y = y := hy.2.2
    have ht0 : tapePartB 0 y = y := by
      calc
        tapePartB 0 y = tapePartB (1 - 1) (markerPartB 1 y) := by rw [h1]
        _ = markerPartB 1 (homogPart 1 y) := (markerPartB_homogPart 1 1 y).symm
        _ = y := by rw [h2, h1]
    have hx1 : y = W.evalHom (markerPartA 1 x) := by
      change W.evalHom x = y at hx
      rw [← h1, ← hx, markerPartB_evalHom]
    rw [← ht0, hx1]
    exact tapePartB_zero_eval_of_markerOne W (gradeProj_idem markerDegA 1 x)
  rw [hbot]
  simp

private noncomputable def oneMarkerHomogSubA (K Alph RuleIdx : Type*) [Field K] (r m : ℕ) :
    Submodule K (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) where
  carrier := { x | markerPartA 1 x = x ∧ homogPart m x = x }
  zero_mem' := ⟨map_zero _, homogPart_zero m⟩
  add_mem' ha hb := ⟨by rw [map_add, ha.1, hb.1], by rw [homogPart_add, ha.2, hb.2]⟩
  smul_mem' c a ha := ⟨by rw [map_smul, ha.1], by rw [homogPart_smul, ha.2]⟩

private noncomputable def oneMarkerKerHomog {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (m : ℕ) :
    Submodule K (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
  LinearMap.ker W.evalHom.toLinearMap ⊓ oneMarkerHomogSubA K Alph RuleIdx r m

private lemma markerPartA_homogPart_comm {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (k m : ℕ) (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :
    markerPartA k (homogPart m x) = homogPart m (markerPartA k x) := by
  apply ext_coeff
  intro w
  rw [markerPartA, coeff_gradeProj, coeff_homogPart, coeff_homogPart, coeff_gradeProj]
  by_cases h1 : markerDegA w = k <;> by_cases h2 : w.length = m <;> simp [h1, h2]

private lemma edgeToWord_length {Alph RuleIdx : Type*} {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (j : Fin r) :
    (edgeToWord e j).length = edgeTapeLen e := by
  simp [edgeToWord, edgeTapeLen]
  omega

private lemma homogPart_edgeToA₁ {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (v : Fin r → K) :
    homogPart (edgeTapeLen e) (edgeToA₁ e v) = edgeToA₁ e v := by
  apply homogPart_eq_self_of_forall_len
  intro w hw
  simp only [edgeToA₁, coeff_sum, coeff_smul, coeff_evalWord] at hw
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  split_ifs at hj with heq
  · subst heq; exact edgeToWord_length e j
  · simp at hj

private noncomputable def evalEdgeHomogMap {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (m : ℕ) :
    oneMarkerHomogSubA K Alph RuleIdx r m →ₗ[K] bigradedSubmodule W 1 (m + 1) where
  toFun x := ⟨W.evalHom x.1,
    ⟨by rw [← evalHom_range_eq_subalgebra W]
        exact ⟨x.1, rfl⟩,
     by rw [markerPartB_evalHom, x.2.1],
     by have ht : tapePartB m (W.evalHom x.1) = W.evalHom x.1 := by
          rw [tapePartB_evalHom, x.2.2]
        have hm : markerPartB 1 (W.evalHom x.1) = W.evalHom x.1 := by
          rw [markerPartB_evalHom, x.2.1]
        apply homogPart_eq_self_of_forall_len
        intro w hw
        have h1 := forall_of_gradeProj_eq_self ht w hw
        have h2 := forall_of_gradeProj_eq_self hm w hw
        have hlen := inrCount_add_inlCount w
        change markerDegB w + tapeLenB w = w.length at hlen
        change tapeLenB w = m at h1
        change markerDegB w = 1 at h2
        omega⟩⟩
  map_add' x₁ x₂ := by ext1; exact map_add W.evalHom x₁.1 x₂.1
  map_smul' c x := by ext1; exact map_smul W.evalHom c x.1

private lemma evalEdgeHomogMap_surjective {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (m : ℕ) :
    Function.Surjective (evalEdgeHomogMap W m) := by
  intro y
  have hy_eval : y.1 ∈ W.evalHom.range := by
    rw [evalHom_range_eq_subalgebra W]; exact y.2.1
  rcases hy_eval with ⟨x, hx⟩
  let x' := homogPart m (markerPartA 1 x)
  have hx'_mem : x' ∈ oneMarkerHomogSubA K Alph RuleIdx r m :=
    ⟨by change markerPartA 1 (homogPart m (markerPartA 1 x)) = homogPart m (markerPartA 1 x)
        rw [markerPartA_homogPart_comm]
        exact congrArg (homogPart m) (gradeProj_idem markerDegA 1 x),
      homogPart_idem m _⟩
  refine ⟨⟨x', hx'_mem⟩, ?_⟩
  ext1
  dsimp only [evalEdgeHomogMap, LinearMap.coe_mk, AddHom.coe_mk]
  change W.evalHom (homogPart m (markerPartA 1 x)) = y.1
  change W.evalHom x = y.1 at hx
  rw [← tapePartB_evalHom, ← markerPartB_evalHom, hx]
  have h1 : markerPartB 1 y.1 = y.1 := y.2.2.1
  have h2 : homogPart (m + 1) y.1 = y.1 := y.2.2.2
  calc
    tapePartB m (markerPartB 1 y.1) = tapePartB (m + 1 - 1) (markerPartB 1 y.1) := rfl
    _ = markerPartB 1 (homogPart (m + 1) y.1) := (markerPartB_homogPart 1 (m + 1) y.1).symm
    _ = y.1 := by rw [h2, h1]

private lemma ker_evalEdgeHomogMap_finrank {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (m : ℕ) :
    Module.finrank K (LinearMap.ker (evalEdgeHomogMap W m)) =
      Module.finrank K (oneMarkerKerHomog W m) := by
  let e : LinearMap.ker (evalEdgeHomogMap W m) ≃ₗ[K] oneMarkerKerHomog W m :=
    { toFun := fun x => ⟨x.1.1, by
        have hker : W.evalHom x.1.1 = 0 := congrArg Subtype.val x.2
        exact ⟨hker, x.1.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, by
        ext1
        exact x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

private instance oneMarkerHomogSubA_finiteDimensional {K Alph RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype RuleIdx] (r m : ℕ) :
    FiniteDimensional K (oneMarkerHomogSubA K Alph RuleIdx r m) := by
  cases m with
  | zero =>
    have hbot : oneMarkerHomogSubA K Alph RuleIdx r 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply ext_coeff
      intro w
      rw [coeff_zero]
      by_contra hnz
      have h1 := forall_of_gradeProj_eq_self hx.1 w hnz
      have h2 := forall_len_of_homogPart_eq_self hx.2 w hnz
      have hle := inrCount_le_length w
      change markerDegA w = 1 at h1
      change markerDegA w ≤ w.length at hle
      omega
    rw [hbot]; infer_instance
  | succ m' =>
    let W_sub : Finset (List (Alph ⊕ (RuleIdx × Fin r))) :=
      (Finset.univ : Finset (Fin (m' + 1) → Alph ⊕ (RuleIdx × Fin r))).image List.ofFn
    let B : Submodule K (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
      Submodule.span K (W_sub.image (evalWord (K := K)) : Set (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))))
    have hle : oneMarkerHomogSubA K Alph RuleIdx r (m' + 1) ≤ B := by
      intro x hx
      rw [← sum_coeff_evalWord x]
      refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hw_len : (FreeMonoid.toList w).length = m' + 1 :=
        forall_len_of_homogPart_eq_self hx.2 _ (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨FreeMonoid.toList w, ?_, rfl⟩)
      exact Finset.mem_image.mpr ⟨(tapeWordEquivFun (m' + 1)).symm ⟨FreeMonoid.toList w, hw_len⟩,
        Finset.mem_univ _,
        congrArg Subtype.val ((tapeWordEquivFun (m' + 1)).apply_symm_apply ⟨_, hw_len⟩)⟩
    have : Module.Finite K B := Module.Finite.span_of_finite K (Finset.finite_toSet _)
    let f : oneMarkerHomogSubA K Alph RuleIdx r (m' + 1) →ₗ[K] B :=
      Submodule.inclusion hle
    exact Module.Finite.of_injective f (Submodule.inclusion_injective hle)

private lemma exists_map_inl_of_inrCount_zero {α β : Type*} :
    ∀ (w : List (α ⊕ β)), inrCount w = 0 → ∃ v : List α, w = v.map Sum.inl
  | [], _ => ⟨[], rfl⟩
  | Sum.inl a :: w, hw => by
    obtain ⟨v, hv⟩ := exists_map_inl_of_inrCount_zero w hw
    exact ⟨a :: v, by simp [hv]⟩
  | Sum.inr _ :: _, hw => by simp at hw

private def OneMarkerEdgeIdx (Alph RuleIdx : Type*) (r m : ℕ) : Type _ :=
  { p : (List Alph × RuleIdx × List Alph) × Fin r // edgeTapeLen p.1 = m }

private instance oneMarkerEdgeIdx_finite {Alph RuleIdx : Type*} [Finite Alph] [Finite RuleIdx]
    (r m : ℕ) : Finite (OneMarkerEdgeIdx Alph RuleIdx r m) := by
  let toProd : OneMarkerEdgeIdx Alph RuleIdx r m →
      (Fin m → Option Alph) × RuleIdx × Fin r × (Fin m → Option Alph) :=
    fun ⟨⟨⟨u, ρ, v⟩, j⟩, _⟩ => (fun i => u[i.1]?, ρ, j, fun i => v[i.1]?)
  have hinj : Function.Injective toProd := by
    rintro ⟨⟨⟨u₁, ρ₁, v₁⟩, j₁⟩, h₁⟩ ⟨⟨⟨u₂, ρ₂, v₂⟩, j₂⟩, h₂⟩ h
    simp only [toProd, Prod.mk.injEq] at h
    rcases h with ⟨hu, rfl, rfl, hv⟩
    simp only [edgeTapeLen] at h₁ h₂
    have hu_eq := list_eq_of_getElem?_eq_of_le (by omega) (by omega) (congrFun hu)
    have hv_eq := list_eq_of_getElem?_eq_of_le (by omega) (by omega) (congrFun hv)
    subst hu_eq; subst hv_eq
    rfl
  exact Finite.of_injective toProd hinj

private noncomputable instance oneMarkerEdgeIdx_fintype {Alph RuleIdx : Type*}
    [Finite Alph] [Finite RuleIdx] (r m : ℕ) : Fintype (OneMarkerEdgeIdx Alph RuleIdx r m) :=
  Fintype.ofFinite _

private lemma finrank_oneMarkerHomogSubA {K Alph RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype RuleIdx] (r m : ℕ)
    [FiniteDimensional K (oneMarkerHomogSubA K Alph RuleIdx r m)] :
    Module.finrank K (oneMarkerHomogSubA K Alph RuleIdx r m) =
      if m = 0 then 0 else
        ∑ a ∈ Finset.range m,
          Fintype.card Alph ^ a * (Fintype.card RuleIdx * r) * Fintype.card Alph ^ (m - 1 - a) := by
  cases m with
  | zero =>
    have hbot : oneMarkerHomogSubA K Alph RuleIdx r 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply ext_coeff
      intro w
      rw [coeff_zero]
      by_contra hnz
      have h1 := forall_of_gradeProj_eq_self hx.1 w hnz
      have h2 := forall_len_of_homogPart_eq_self hx.2 w hnz
      have hle := inrCount_le_length w
      change markerDegA w = 1 at h1
      change markerDegA w ≤ w.length at hle
      omega
    rw [hbot]
    simp
  | succ m' =>
    let eLin : (OneMarkerEdgeIdx Alph RuleIdx r (m' + 1) → K) ≃ₗ[K]
        oneMarkerHomogSubA K Alph RuleIdx r (m' + 1) :=
      { toFun := fun f =>
          ⟨∑ p : OneMarkerEdgeIdx Alph RuleIdx r (m' + 1),
              f p • evalWord (edgeToWord p.1.1 p.1.2),
            ⟨by rw [map_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [map_smul]
                congr 1
                have h1 := markerPartA_edgeToA₁ (K := K) p.1.1 (Pi.single p.1.2 1)
                have heq : edgeToA₁ (K := K) p.1.1 (Pi.single p.1.2 1) =
                    evalWord (edgeToWord p.1.1 p.1.2) := by
                  simp [edgeToA₁, Pi.single_apply]
                rwa [heq] at h1,
             by rw [homogPart_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [homogPart_smul]
                congr 1
                apply homogPart_eq_self_of_forall_len
                intro w hw
                rw [coeff_evalWord] at hw
                split_ifs at hw with heq
                · subst heq; rw [edgeToWord_length, p.2]
                · exact absurd rfl hw⟩⟩
        map_add' := fun f₁ f₂ => by ext; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f => by ext; simp [Finset.smul_sum, smul_smul]
        invFun := fun x p => coeff (edgeToWord p.1.1 p.1.2) x.1
        left_inv := fun f => by
          ext p
          dsimp only
          rw [coeff_sum, Finset.sum_eq_single p]
          · rw [coeff_smul, coeff_evalWord, ite_eq_left rfl]
            simp
          · intro p' _ hne
            rw [coeff_smul, coeff_evalWord, ite_eq_right]
            · simp
            · intro heq
              apply hne
              rcases edgeToWord_inj heq with ⟨he, hj⟩
              exact Subtype.ext (Prod.ext he hj)
          · intro hnot; exact absurd (Finset.mem_univ p) hnot
        right_inv := fun x => by
          ext1
          dsimp only
          apply ext_coeff
          intro w
          rw [coeff_sum]
          by_cases hw : markerDegA w = 1 ∧ w.length = m' + 1
          · have hpos : 0 < inrCount w := by change 0 < markerDegA w; omega
            rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
              ⟨⟨u, ⟨ρ, j⟩, rest⟩, hsp⟩
            have hlist := (splitFirstInr_eq_some_iff _ _ _ _).mp hsp.symm
            have hrest0 : inrCount rest = 0 := by
              have h1 := inrCount_eq_of_splitFirstInr hsp.symm
              change markerDegA w = inrCount rest + 1 at h1
              omega
            rcases exists_map_inl_of_inrCount_zero rest hrest0 with ⟨v, rfl⟩
            have hw_eq : w = edgeToWord (u, ρ, v) j := by
              simpa [edgeToWord] using hlist
            have hlen_e : edgeTapeLen (u, ρ, v) = m' + 1 := by
              rw [← edgeToWord_length (u, ρ, v) j, ← hw_eq, hw.2]
            let p : OneMarkerEdgeIdx Alph RuleIdx r (m' + 1) := ⟨((u, ρ, v), j), hlen_e⟩
            rw [Finset.sum_eq_single p]
            · rw [coeff_smul, coeff_evalWord, ite_eq_left hw_eq.symm, ← hw_eq]
              simp
            · intro p' _ hne
              rw [coeff_smul, coeff_evalWord, ite_eq_right]
              · simp
              · intro heq
                apply hne
                rw [hw_eq] at heq
                rcases edgeToWord_inj heq with ⟨he, hj⟩
                exact Subtype.ext (Prod.ext he hj)
            · intro hnot; exact absurd (Finset.mem_univ p) hnot
          · have hx0 : coeff w x.1 = 0 := by
              by_contra hnz
              exact hw ⟨forall_of_gradeProj_eq_self x.2.1 w hnz,
                forall_len_of_homogPart_eq_self x.2.2 w hnz⟩
            rw [hx0]
            apply Finset.sum_eq_zero
            intro p _
            rw [coeff_smul, coeff_evalWord, ite_eq_right]
            · simp
            · intro heq
              apply hw
              rw [← heq]
              refine ⟨?_, ?_⟩
              · simp [markerDegA, edgeToWord, inrCount_append]
              · rw [edgeToWord_length, p.2] }
    rw [ite_eq_right (Nat.succ_ne_zero m'), ← eLin.finrank_eq, Module.finrank_pi_fintype]
    simp only [Module.finrank_self (R := K)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.range (m' + 1)) (g := fun p : OneMarkerEdgeIdx Alph RuleIdx r (m' + 1) => p.1.1.1.length)
        (fun p _ => Finset.mem_range.mpr (by have := p.2; simp only [edgeTapeLen] at this; omega))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_lt : a < m' + 1 := Finset.mem_range.mp ha
    let ProdA := (Fin a → Alph) × RuleIdx × Fin r × (Fin (m' - a) → Alph)
    have hcard_filt :
        (∑ _p ∈ (Finset.univ : Finset (OneMarkerEdgeIdx Alph RuleIdx r (m' + 1))).filter
            (fun p => p.1.1.1.length = a), 1) =
          Fintype.card ProdA := by
      rw [← Finset.card_eq_sum_ones]
      change _ = (Finset.univ : Finset ProdA).card
      refine Finset.card_bij
        (fun p hp =>
          have hlen := p.2
          have hua : p.1.1.1.length = a := (Finset.mem_filter.mp hp).2
          have hva : p.1.1.2.2.length = m' - a := by simp only [edgeTapeLen] at hlen; omega
          ((tapeWordEquivFun a).symm ⟨p.1.1.1, hua⟩, p.1.1.2.1, p.1.2,
            (tapeWordEquivFun (m' - a)).symm ⟨p.1.1.2.2, hva⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => by
          have hua₁ := (Finset.mem_filter.mp hp₁).2
          have hua₂ := (Finset.mem_filter.mp hp₂).2
          have hlen₁ := p₁.2
          have hlen₂ := p₂.2
          have hva₁ : p₁.1.1.2.2.length = m' - a := by simp only [edgeTapeLen] at hlen₁; omega
          have hva₂ : p₂.1.1.2.2.length = m' - a := by simp only [edgeTapeLen] at hlen₂; omega
          have hu := congrArg Prod.fst h
          have hρ := congrArg (fun q : ProdA => q.2.1) h
          have hj := congrArg (fun q : ProdA => q.2.2.1) h
          have hv := congrArg (fun q : ProdA => q.2.2.2) h
          have hu' : p₁.1.1.1 = p₂.1.1.1 := by
            have := congrArg (fun g => (tapeWordEquivFun a g).1) hu
            simpa using this
          have hv' : p₁.1.1.2.2 = p₂.1.1.2.2 := by
            have := congrArg (fun g => (tapeWordEquivFun (m' - a) g).1) hv
            simpa using this
          exact Subtype.ext (Prod.ext (Prod.ext hu' (Prod.ext hρ hv')) hj))
        (fun ⟨fu, ρ, j, fv⟩ _ => by
          refine ⟨⟨⟨⟨List.ofFn fu, ρ, List.ofFn fv⟩, j⟩, by
            simp only [edgeTapeLen, List.length_ofFn]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.length_ofFn⟩, ?_⟩
          refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
          · exact (tapeWordEquivFun a).symm_apply_apply fu
          · exact (tapeWordEquivFun (m' - a)).symm_apply_apply fv)
    rw [hcard_filt, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hsub : m' + 1 - 1 - a = m' - a := by omega
    rw [hsub]
    ring

private abbrev WrapTriple {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) : Type _ :=
  { t : List Alph × List (List Alph × RuleIdx × List Alph) × List Alph //
    W.IsCanonCore t.2.1 ∧ t.1.length + (coreTapeLen t.2.1 + 1) + t.2.2.length = n }

private instance wrapTriple_finite {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) : Finite (WrapTriple W n) := by
  classical
  let canonUnion : Finset (List (List Alph × RuleIdx × List Alph)) :=
    (Finset.range (n + 1)).biUnion fun d => (finite_canonCoreCycles_of_deg W d).toFinset
  let toProd : WrapTriple W n →
      (Fin n → Option Alph) × canonUnion × (Fin n → Option Alph) :=
    fun ⟨⟨p, c₀, s⟩, hc, hlen⟩ =>
      ⟨fun i => p[i.1]?,
       ⟨c₀, Finset.mem_biUnion.mpr ⟨coreTapeLen c₀ + 1,
         Finset.mem_range.mpr (by dsimp only at hlen; omega),
         (finite_canonCoreCycles_of_deg W _).mem_toFinset.mpr ⟨hc, rfl⟩⟩⟩,
       fun i => s[i.1]?⟩
  have hinj : Function.Injective toProd := by
    rintro ⟨⟨p₁, c₁, s₁⟩, hc₁, hlen₁⟩ ⟨⟨p₂, c₂, s₂⟩, hc₂, hlen₂⟩ h
    simp only [toProd, Prod.mk.injEq] at h
    rcases h with ⟨hp, hc_eq, hs⟩
    have hc' : c₁ = c₂ := congrArg Subtype.val hc_eq
    have hp_le₁ : p₁.length ≤ n := by dsimp only at hlen₁; omega
    have hp_le₂ : p₂.length ≤ n := by dsimp only at hlen₂; omega
    have hs_le₁ : s₁.length ≤ n := by dsimp only at hlen₁; omega
    have hs_le₂ : s₂.length ≤ n := by dsimp only at hlen₂; omega
    have hp' : p₁ = p₂ := list_eq_of_getElem?_eq_of_le hp_le₁ hp_le₂ (congrFun hp)
    have hs' : s₁ = s₂ := list_eq_of_getElem?_eq_of_le hs_le₁ hs_le₂ (congrFun hs)
    subst hc'; subst hp'; subst hs'
    rfl
  exact Finite.of_injective toProd hinj

private noncomputable instance wrapTriple_fintype {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (n : ℕ) : Fintype (WrapTriple W n) :=
  Fintype.ofFinite _

private lemma homogPart_wrap_cycleElement {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {p s : List Alph} {c : List (List Alph × RuleIdx × List Alph)}
    (hc : W.IsSimpleCycle c) {v : Fin r → K} (hv : v ∈ coreEigenspace W c)
    {m : ℕ} (hm : p.length + coreTapeLen c + s.length = m) :
    homogPart m (embedTapeA (evalWord p) * cycleElement W c v * embedTapeA (evalWord s)) =
      embedTapeA (evalWord p) * cycleElement W c v * embedTapeA (evalWord s) := by
  have hp_hom : homogPart p.length
      (embedTapeA (K := K) (Alph := Alph) (RuleIdx := RuleIdx) (r := r) (evalWord p)) =
      embedTapeA (evalWord p) := by
    rw [embedTapeA_evalWord]
    apply homogPart_eq_self_of_forall_len
    intro w hw
    rw [coeff_evalWord] at hw
    split_ifs at hw with heq
    · subst heq; simp
    · exact absurd rfl hw
  have hs_hom : homogPart s.length
      (embedTapeA (K := K) (Alph := Alph) (RuleIdx := RuleIdx) (r := r) (evalWord s)) =
      embedTapeA (evalWord s) := by
    rw [embedTapeA_evalWord]
    apply homogPart_eq_self_of_forall_len
    intro w hw
    rw [coeff_evalWord] at hw
    split_ifs at hw with heq
    · subst heq; simp
    · exact absurd rfl hw
  have hc_hom : homogPart (coreTapeLen c) (cycleElement W c v) = cycleElement W c v := by
    rw [cycleElement_eq_sum_getElem W hc hv, homogPart_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hlen := edgeTapeLen_eq_coreTapeLen hc.1 (List.getElem_mem idx.2)
    rw [← hlen]
    exact homogPart_edgeToA₁ _ _
  have h1 := homogPart_mul_of_add rfl hp_hom hc_hom
  exact homogPart_mul_of_add hm h1 hs_hom

private lemma finrank_oneMarkerKerHomog {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne) (m : ℕ) :
    Module.finrank K (oneMarkerKerHomog W m) =
      if m = 0 then 0 else
        ∑ a ∈ Finset.range (m + 2),
          ∑ d ∈ Finset.range (m + 1 - a + 1),
            Fintype.card Alph ^ a * coreCycleCoeff W d * Fintype.card Alph ^ (m + 1 - a - d) := by
  classical
  cases m with
  | zero =>
    have hbot : oneMarkerKerHomog W 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply ext_coeff
      intro w
      rw [coeff_zero]
      by_contra hnz
      have h1 := forall_of_gradeProj_eq_self hx.2.1 w hnz
      have h2 := forall_len_of_homogPart_eq_self hx.2.2 w hnz
      have hle := inrCount_le_length w
      change markerDegA w = 1 at h1
      change markerDegA w ≤ w.length at hle
      omega
    rw [hbot, ite_eq_left rfl]
    simp
  | succ m' =>
    let n := m' + 2
    let toKer : ((t : WrapTriple W n) → coreEigenspace W t.1.2.1) →ₗ[K] oneMarkerKerHomog W (m' + 1) :=
      { toFun := fun f =>
          ⟨∑ t : WrapTriple W n,
            embedTapeA (evalWord t.1.1) * cycleElement W t.1.2.1 (f t).1 *
              embedTapeA (evalWord t.1.2.2),
            ⟨by change W.evalHom (∑ t : WrapTriple W n, _) = 0
                rw [map_sum]
                apply Finset.sum_eq_zero
                intro t _
                have hzero : W.evalHom (cycleElement W t.1.2.1 (f t).1) = 0 :=
                  evalHom_cycleElement_eq_zero W t.2.1.1.1
                    ((mem_coreEigenspace_iff W t.1.2.1 (f t).1).mp (f t).2)
                rw [map_mul, map_mul, hzero, mul_zero, zero_mul],
             ⟨by rw [map_sum]
                 refine Finset.sum_congr rfl fun t _ => ?_
                 have h1 := markerPartA_mul_of_add (Nat.zero_add 1)
                   (markerPartA_embedTapeA (RuleIdx := RuleIdx) (r := r) (evalWord t.1.1))
                   (markerPartA_cycleElement W t.1.2.1 (f t).1)
                 exact markerPartA_mul_of_add (Nat.add_zero 1) h1
                   (markerPartA_embedTapeA (RuleIdx := RuleIdx) (r := r) (evalWord t.1.2.2)),
              by rw [homogPart_sum]
                 refine Finset.sum_congr rfl fun t _ => ?_
                 have hlen_t : t.1.1.length + coreTapeLen t.1.2.1 + t.1.2.2.length = m' + 1 := by
                   have h2 := t.2.2
                   omega
                 exact homogPart_wrap_cycleElement W t.2.1.1.1 (f t).2 hlen_t⟩⟩⟩
        map_add' := fun f₁ f₂ => by
          ext1; dsimp only
          rw [Submodule.coe_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Pi.add_apply, Submodule.coe_add,
            cycleElement_add_core W t.2.1.1.1 (f₁ t).2 (f₂ t).2, mul_add, add_mul]
        map_smul' := fun c f => by
          ext1; dsimp only [RingHom.id_apply]
          rw [Submodule.coe_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Pi.smul_apply, SetLike.val_smul,
            cycleElement_smul_core W t.2.1.1.1 c (f t).2, mul_smul_comm, smul_mul_assoc] }
    have htoKer_inj : Function.Injective toKer := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hf0 : (toKer f).1 = 0 := congrArg Subtype.val hf
      ext t₀ i
      rcases t₀ with ⟨⟨p₀, c₀, s₀⟩, hc₀, hlen₀⟩
      have hpos₀ : 0 < c₀.length := List.length_pos_of_ne_nil hc₀.1.1.1.1
      let e₀ := wrapEdge p₀ s₀ c₀[0]
      have hcoeff0 := congrArg (fun z => (evalEdgeCoeff (K := K) e₀ z) i) hf0
      rw [map_zero, Pi.zero_apply] at hcoeff0
      dsimp only [toKer, LinearMap.coe_mk, AddHom.coe_mk] at hcoeff0
      rw [map_sum, Finset.sum_apply] at hcoeff0
      let t0_sub : WrapTriple W n := ⟨(p₀, c₀, s₀), hc₀, hlen₀⟩
      rw [Finset.sum_eq_single t0_sub] at hcoeff0
      · have hwrap0 : embedTapeA (evalWord p₀) * cycleElement W c₀ (f t0_sub).1 *
            embedTapeA (evalWord s₀) =
            cycleElement W (c₀.map (wrapEdge p₀ s₀)) (f t0_sub).1 :=
          (cycleElement_map_wrapEdge W p₀ s₀ hc₀.1.1 (f t0_sub).2).symm
        rw [hwrap0] at hcoeff0
        have he₀_eq : e₀ = (c₀.map (wrapEdge p₀ s₀))[0]'(by simpa using hpos₀) := by simp [e₀]
        have hself := evalEdgeCoeff_cycleElement_self W
          ((isSimpleCycle_map_wrapEdge_iff W p₀ s₀ c₀).mpr hc₀.1.1) (f t0_sub).1
        rw [← he₀_eq] at hself
        rw [hself] at hcoeff0
        exact hcoeff0
      · intro t _ hne
        have hwrap_t : embedTapeA (evalWord t.1.1) * cycleElement W t.1.2.1 (f t).1 *
            embedTapeA (evalWord t.1.2.2) =
            cycleElement W (t.1.2.1.map (wrapEdge t.1.1 t.1.2.2)) (f t).1 :=
          (cycleElement_map_wrapEdge W t.1.1 t.1.2.2 t.2.1.1.1 (f t).2).symm
        rw [hwrap_t]
        have hnot : e₀ ∉ t.1.2.1.map (wrapEdge t.1.1 t.1.2.2) := by
          intro hmem
          have he₀_mem : e₀ ∈ c₀.map (wrapEdge p₀ s₀) :=
            List.mem_map.mpr ⟨c₀[0], List.getElem_mem hpos₀, rfl⟩
          obtain ⟨hp, hs, hc⟩ := canonCore_wrapEdge_eq_of_share_edge W hout hc₀ t.2.1 he₀_mem hmem
          apply hne
          rcases t with ⟨⟨pt, ct, st⟩, hct, hlent⟩
          dsimp only at hp hs hc
          subst hp; subst hs; subst hc
          rfl
        change coeff (edgeToWord e₀ i) (cycleElement W (t.1.2.1.map (wrapEdge t.1.1 t.1.2.2)) (f t).1) = 0
        rw [coeff_edgeToWord_cycleElement, cycleFinsupp_eq_zero_of_not_mem W _ _ hnot]
        rfl
      · intro hnot; exact absurd (Finset.mem_univ t0_sub) hnot
    have htoKer_surj : Function.Surjective toKer := by
      intro ⟨x, hx0, hx1, hx_hom⟩
      obtain ⟨L, hL_prop, _, hx_sum⟩ := oneMarker_decomp_cycles W hout hx1 hx0
      have hlist_hom : ∀ L₀ : List ((_ : List (List Alph × RuleIdx × List Alph)) × (Fin r → K)),
          homogPart (m' + 1) (L₀.map (fun p => cycleElement W p.1 p.2)).sum =
            (L₀.map (fun p => homogPart (m' + 1) (cycleElement W p.1 p.2))).sum := by
        intro L₀
        induction L₀ with
        | nil => simp [homogPart_zero]
        | cons p L' ih =>
          rw [List.map_cons, List.sum_cons, homogPart_add, ih, List.map_cons, List.sum_cons]
      have hx_eq : (L.map (fun p => homogPart (m' + 1) (cycleElement W p.1 p.2))).sum = x := by
        rw [← hlist_hom L, ← hx_sum, hx_hom]
      have hterm_ex : ∀ p ∈ L, ∃ f_p : ((t : WrapTriple W n) → coreEigenspace W t.1.2.1),
          (toKer f_p).1 = homogPart (m' + 1) (cycleElement W p.1 p.2) := by
        intro p hp
        have hc_simp := (hL_prop p hp).1
        have hv_ker : p.2 ∈ coreEigenspace W p.1 :=
          (mem_coreEigenspace_iff W p.1 p.2).mpr (hL_prop p hp).2.2
        have hpos_p : 0 < p.1.length := List.length_pos_of_ne_nil hc_simp.1.1
        let e_p := p.1[0]
        have hp_hom : homogPart (edgeTapeLen e_p) (cycleElement W p.1 p.2) = cycleElement W p.1 p.2 := by
          rw [cycleElement_eq_sum_getElem W hc_simp hv_ker, homogPart_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have heq_len := edgeTapeLen_const_of_isCycle hc_simp.1 p.1[idx.1] (List.getElem_mem idx.2)
          rw [List.head_eq_getElem hc_simp.1.1] at heq_len
          rw [← heq_len]
          exact homogPart_edgeToA₁ _ _
        by_cases hlen_p : edgeTapeLen e_p = m' + 1
        · rw [hlen_p] at hp_hom
          rw [hp_hom]
          obtain ⟨pref, suff, c_core, hc_core, hc_eq⟩ :=
            exists_coreCycle_of_isSimpleCycle W hc_simp
          obtain ⟨k, _, hk_min⟩ := exists_rotate_isMinStart W hc_core.1
          let c₀ := c_core.rotate k
          have hc₀_canon : W.IsCanonCore c₀ := ⟨isCoreCycle_rotate hc_core k, hk_min⟩
          have hv_core : p.2 ∈ coreEigenspace W c_core := by
            rw [mem_coreEigenspace_iff]
            have := (mem_coreEigenspace_iff W p.1 p.2).mp hv_ker
            rwa [hc_eq, cycleRules_map_wrapEdge] at this
          let v₀ := rotateEigenspaceEquiv W c_core k ⟨p.2, hv_core⟩
          have hlen_t : pref.length + (coreTapeLen c₀ + 1) + suff.length = n := by
            have hmem_e : e_p ∈ c_core.map (wrapEdge pref suff) := by
              rw [← hc_eq]; exact List.getElem_mem hpos_p
            rcases List.mem_map.mp hmem_e with ⟨ec, hec, hec_eq⟩
            have hlen_ec : edgeTapeLen ec = coreTapeLen c₀ := by
              have hlen1 := edgeTapeLen_eq_coreTapeLen hc_core.1.1 hec
              have hlen2 : coreTapeLen c₀ = coreTapeLen c_core := by
                have hc₀_pos := List.length_pos_of_ne_nil hc₀_canon.1.1.1.1
                have hm0 : c₀[0] ∈ c_core := by
                  rw [← List.mem_rotate (l := c_core) (n := k)]
                  exact List.getElem_mem hc₀_pos
                rw [coreTapeLen, coreTapeLen,
                  List.head?_eq_some_head hc₀_canon.1.1.1.1,
                  List.head?_eq_some_head hc_core.1.1.1]
                simp only [Option.map_some, Option.getD_some]
                rw [List.head_eq_getElem hc₀_canon.1.1.1.1]
                exact edgeTapeLen_const_of_isCycle hc_core.1.1 _ hm0
              rw [hlen1, hlen2]
            have hlen_wrap : edgeTapeLen e_p = pref.length + coreTapeLen c₀ + suff.length := by
              rw [← hec_eq, ← hlen_ec]
              simp [wrapEdge, edgeTapeLen]
              omega
            omega
          let t_p : WrapTriple W n := ⟨(pref, c₀, suff), hc₀_canon, hlen_t⟩
          let f_p : (t : WrapTriple W n) → coreEigenspace W t.1.2.1 := fun t =>
            if h : t = t_p then h ▸ v₀ else 0
          refine ⟨f_p, ?_⟩
          dsimp only [toKer, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single t_p]
          · simp only [f_p, dite_eq_left rfl]
            dsimp only [t_p, c₀, v₀]
            rw [cycleElement_rotate W hc_core.1 k hv_core,
              ← cycleElement_map_wrapEdge W pref suff hc_core.1 hv_core, ← hc_eq]
          · intro t _ hne
            simp only [f_p, dite_eq_right hne, Submodule.coe_zero]
            have hce0 : cycleElement W t.1.2.1 (0 : Fin r → K) = 0 := by
              have h0_mem : (0 : Fin r → K) ∈ coreEigenspace W t.1.2.1 := Submodule.zero_mem _
              have hadd := cycleElement_add_core W t.2.1.1.1 h0_mem h0_mem
              rw [add_zero] at hadd
              have hsub := congrArg (fun z => z - cycleElement W t.1.2.1 (0 : Fin r → K)) hadd
              simpa using hsub.symm
            rw [hce0, mul_zero, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ t_p) hnot
        · refine ⟨0, ?_⟩
          rw [map_zero]
          change (0 : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) = homogPart (m' + 1) (cycleElement W p.1 p.2)
          rw [← hp_hom, homogPart_homogPart_ne (Ne.symm hlen_p)]
      choose f_of hf_of using fun p : { p // p ∈ L } => hterm_ex p.1 p.2
      refine ⟨(L.attach.map f_of).sum, ?_⟩
      ext1
      change (toKer (L.attach.map f_of).sum).1 = x
      have hsum_toKer : ∀ xs : List ((t : WrapTriple W n) → coreEigenspace W t.1.2.1),
          (toKer xs.sum).1 = (xs.map (fun f => (toKer f).1)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a as ih => simp [List.sum_cons, map_add, Submodule.coe_add, ih]
      rw [hsum_toKer]
      have hmap_eq : (L.attach.map f_of).map (fun f => (toKer f).1) =
          L.map (fun p => homogPart (m' + 1) (cycleElement W p.1 p.2)) := by
        have h1 : (L.attach.map f_of).map (fun f => (toKer f).1) =
            L.attach.map (fun p => homogPart (m' + 1) (cycleElement W p.1.1 p.1.2)) := by
          rw [List.map_map]
          exact List.map_congr_left fun p _ => hf_of p
        have h2 : L.attach.map (fun p => homogPart (m' + 1) (cycleElement W p.1.1 p.1.2)) =
            L.map (fun p => homogPart (m' + 1) (cycleElement W p.1 p.2)) := by
          simp
        exact h1.trans h2
      rw [hmap_eq, hx_eq]
    have eKer : ((t : WrapTriple W n) → coreEigenspace W t.1.2.1) ≃ₗ[K] oneMarkerKerHomog W (m' + 1) :=
      LinearEquiv.ofBijective toKer ⟨htoKer_inj, htoKer_surj⟩
    rw [ite_eq_right (Nat.succ_ne_zero m'), ← eKer.finrank_eq, Module.finrank_pi_fintype]
    have hsplit1 : (∑ t : WrapTriple W n, Module.finrank K (coreEigenspace W t.1.2.1)) =
        ∑ a ∈ Finset.range (n + 1),
          ∑ t ∈ Finset.univ.filter (fun t : WrapTriple W n => t.1.1.length = a),
            Module.finrank K (coreEigenspace W t.1.2.1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.range (n + 1)) (g := fun t : WrapTriple W n => t.1.1.length)
        (fun t _ => Finset.mem_range.mpr (by
          have h := t.2.2
          change t.1.1.length + (coreTapeLen t.1.2.1 + 1) + t.1.2.2.length = n at h
          omega))]
    have hsplit2 : ∀ a ∈ Finset.range (n + 1),
        (∑ t ∈ Finset.univ.filter (fun t : WrapTriple W n => t.1.1.length = a),
          Module.finrank K (coreEigenspace W t.1.2.1)) =
        ∑ d ∈ Finset.range (n - a + 1),
          ∑ t ∈ Finset.univ.filter
            (fun t : WrapTriple W n => t.1.1.length = a ∧ coreTapeLen t.1.2.1 + 1 = d),
            Module.finrank K (coreEigenspace W t.1.2.1) := by
      intro a _
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun t : WrapTriple W n => t.1.1.length = a)
        (t := Finset.range (n - a + 1)) (g := fun t : WrapTriple W n => coreTapeLen t.1.2.1 + 1)
        (fun t ht => by
          have ha_eq : t.1.1.length = a := (Finset.mem_filter.mp ht).2
          have h := t.2.2
          change t.1.1.length + (coreTapeLen t.1.2.1 + 1) + t.1.2.2.length = n at h
          exact Finset.mem_range.mpr (by omega))]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsplit1]
    have hn_eq2 : m' + 1 + 2 = n + 1 := rfl
    have hn_eq3 : m' + 1 + 1 = n := rfl
    rw [hn_eq2]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hsplit2 a ha, hn_eq3]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ha_lt : a < n + 1 := Finset.mem_range.mp ha
    have hd_lt : d < n - a + 1 := Finset.mem_range.mp hd
    let CanonD := (finite_canonCoreCycles_of_deg W d).toFinset
    let ProdD := (Fin a → Alph) × CanonD × (Fin (n - a - d) → Alph)
    have hsum_eq :
        (∑ t ∈ Finset.univ.filter
            (fun t : WrapTriple W n => t.1.1.length = a ∧ coreTapeLen t.1.2.1 + 1 = d),
          Module.finrank K (coreEigenspace W t.1.2.1)) =
        ∑ q ∈ (Finset.univ : Finset ProdD), Module.finrank K (coreEigenspace W q.2.1.1) := by
      refine Finset.sum_bij
        (fun t ht =>
          have hfa := Finset.mem_filter.mp ht
          have hlen : t.1.1.length + (coreTapeLen t.1.2.1 + 1) + t.1.2.2.length = n := t.2.2
          have ha_eq : t.1.1.length = a := hfa.2.1
          have hd_eq : coreTapeLen t.1.2.1 + 1 = d := hfa.2.2
          have h_s : t.1.2.2.length = n - a - d := by omega
          ((tapeWordEquivFun a).symm ⟨t.1.1, ha_eq⟩,
           ⟨t.1.2.1, (finite_canonCoreCycles_of_deg W d).mem_toFinset.mpr ⟨t.2.1, hd_eq⟩⟩,
           (tapeWordEquivFun (n - a - d)).symm ⟨t.1.2.2, h_s⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ h => by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hlen₁ : t₁.1.1.length + (coreTapeLen t₁.1.2.1 + 1) + t₁.1.2.2.length = n := t₁.2.2
          have hlen₂ : t₂.1.1.length + (coreTapeLen t₂.1.2.1 + 1) + t₂.1.2.2.length = n := t₂.2.2
          have ha₁ : t₁.1.1.length = a := h1.1
          have hd₁ : coreTapeLen t₁.1.2.1 + 1 = d := h1.2
          have ha₂ : t₂.1.1.length = a := h2.1
          have hd₂ : coreTapeLen t₂.1.2.1 + 1 = d := h2.2
          have hs₁ : t₁.1.2.2.length = n - a - d := by omega
          have hs₂ : t₂.1.2.2.length = n - a - d := by omega
          have hp_eq := congrArg Prod.fst h
          have hc_eq := congrArg (fun q : ProdD => q.2.1) h
          have hs_eq := congrArg (fun q : ProdD => q.2.2) h
          have hp_w : t₁.1.1 = t₂.1.1 := by
            have := congrArg (fun g => (tapeWordEquivFun a g).1) hp_eq
            simpa using this
          have hc_w : t₁.1.2.1 = t₂.1.2.1 := congrArg Subtype.val hc_eq
          have hs_w : t₁.1.2.2 = t₂.1.2.2 := by
            have := congrArg (fun g => (tapeWordEquivFun (n - a - d) g).1) hs_eq
            simpa using this
          exact Subtype.ext (Prod.ext hp_w (Prod.ext hc_w hs_w)))
        (fun ⟨fp, ⟨c₀, hc₀⟩, fs⟩ _ => by
          have hc₀' := (finite_canonCoreCycles_of_deg W d).mem_toFinset.mp hc₀
          have hlen_t : (List.ofFn fp).length + (coreTapeLen c₀ + 1) + (List.ofFn fs).length = n := by
            simp only [List.length_ofFn, hc₀'.2]; omega
          refine ⟨⟨(List.ofFn fp, c₀, List.ofFn fs), hc₀'.1, hlen_t⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.length_ofFn, hc₀'.2⟩, ?_⟩
          refine Prod.ext ?_ (Prod.ext rfl ?_)
          · exact (tapeWordEquivFun a).symm_apply_apply fp
          · exact (tapeWordEquivFun (n - a - d)).symm_apply_apply fs)
        (fun _ _ => rfl)
    have hprod_sum :
        (∑ q ∈ (Finset.univ : Finset ProdD), Module.finrank K (coreEigenspace W q.2.1.1)) =
          ∑ _fp : Fin a → Alph, ∑ c₀ : CanonD, ∑ _fs : Fin (n - a - d) → Alph,
            Module.finrank K (coreEigenspace W c₀.1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hsum_eq, hprod_sum]
    have hinner : ∀ (c₀ : CanonD),
        (∑ _fs : Fin (n - a - d) → Alph, Module.finrank K (coreEigenspace W c₀.1)) =
          Module.finrank K (coreEigenspace W c₀.1) * Fintype.card Alph ^ (n - a - d) := by
      intro c₀
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
        mul_comm]
    have hmid :
        (∑ c₀ : CanonD, Module.finrank K (coreEigenspace W c₀.1) * Fintype.card Alph ^ (n - a - d)) =
          coreCycleCoeff W d * Fintype.card Alph ^ (n - a - d) := by
      rw [← Finset.sum_mul, Finset.sum_coe_sort CanonD (fun c => Module.finrank K (coreEigenspace W c))]
      rfl
    have hfp :
        (∑ _fp : Fin a → Alph, ∑ c₀ : CanonD, ∑ _fs : Fin (n - a - d) → Alph,
            Module.finrank K (coreEigenspace W c₀.1)) =
          ∑ _fp : Fin a → Alph, coreCycleCoeff W d * Fintype.card Alph ^ (n - a - d) := by
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp_rw [hinner]
      exact hmid
    rw [hfp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    ring

private instance oneMarkerKerHomog_finiteDimensional {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (m : ℕ) :
    FiniteDimensional K (oneMarkerKerHomog W m) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective _)

private lemma finrank_oneMarkerHomogSubA_split {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (m : ℕ) :
    bigradedDim W 1 (m + 1) + Module.finrank K (oneMarkerKerHomog W m) =
      Module.finrank K (oneMarkerHomogSubA K Alph RuleIdx r m) := by
  classical
  let b := Module.finBasis K (bigradedSubmodule W 1 (m + 1))
  let lift : Fin (Module.finrank K (bigradedSubmodule W 1 (m + 1))) →
      oneMarkerHomogSubA K Alph RuleIdx r m :=
    fun i => Classical.choose (evalEdgeHomogMap_surjective W m (b i))
  have hlift : ∀ i : Fin (Module.finrank K (bigradedSubmodule W 1 (m + 1))),
      evalEdgeHomogMap W m (lift i) = b i :=
    fun i => Classical.choose_spec (evalEdgeHomogMap_surjective W m (b i))
  let g : bigradedSubmodule W 1 (m + 1) →ₗ[K] oneMarkerHomogSubA K Alph RuleIdx r m :=
    b.constr K lift
  have hfg : ∀ y, evalEdgeHomogMap W m (g y) = y := by
    have hcomp : (evalEdgeHomogMap W m).comp g = LinearMap.id :=
      b.ext fun i => by
        dsimp only [LinearMap.comp_apply, LinearMap.id_apply, g]
        rw [Module.Basis.constr_basis, hlift i]
    intro y
    exact LinearMap.congr_fun hcomp y
  let e : (bigradedSubmodule W 1 (m + 1) × oneMarkerKerHomog W m) ≃ₗ[K]
      oneMarkerHomogSubA K Alph RuleIdx r m :=
    { toFun := fun ⟨y, k⟩ => g y + ⟨k.1, k.2.2⟩
      map_add' := fun ⟨y₁, k₁⟩ ⟨y₂, k₂⟩ => by
        ext1
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [Submodule.coe_add, Submodule.coe_add, map_add, Submodule.coe_add,
          Submodule.coe_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun c ⟨y, k⟩ => by
        ext1
        change (g (c • y)).1 + (c • k).1 = c • ((g y).1 + k.1)
        rw [map_smul]
        change c • (g y).1 + c • k.1 = c • ((g y).1 + k.1)
        rw [smul_add]
      invFun := fun x =>
        (evalEdgeHomogMap W m x,
         ⟨x.1 - (g (evalEdgeHomogMap W m x)).1,
          ⟨by change W.evalHom (x.1 - (g (evalEdgeHomogMap W m x)).1) = 0
              rw [map_sub]
              have heq : W.evalHom (g (evalEdgeHomogMap W m x)).1 = W.evalHom x.1 :=
                congrArg Subtype.val (hfg (evalEdgeHomogMap W m x))
              rw [heq, sub_self],
           ⟨by rw [map_sub, x.2.1, (g (evalEdgeHomogMap W m x)).2.1],
            by rw [homogPart_sub, x.2.2, (g (evalEdgeHomogMap W m x)).2.2]⟩⟩⟩)
      left_inv := fun ⟨y, k⟩ => by
        have hk0 : evalEdgeHomogMap W m ⟨k.1, k.2.2⟩ = 0 := by
          ext1; exact k.2.1
        ext1
        · dsimp only
          rw [map_add, hfg, hk0, add_zero]
        · ext1
          dsimp only
          rw [map_add, hfg, hk0, add_zero]
          change (g y).1 + k.1 - (g y).1 = k.1
          abel
      right_inv := fun x => by
        ext1
        dsimp only
        change (g (evalEdgeHomogMap W m x)).1 + (x.1 - (g (evalEdgeHomogMap W m x)).1) = x.1
        abel }
  rw [← e.finrank_eq, Module.finrank_prod]
  rfl

private lemma Rseries_one_eq {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne) :
    Rseries W 1 =
      (((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 - coreCycleSeries W) *
        Rseries W 0 * Rseries W 0 := by
  ext n
  rw [coeff_Rseries, sub_mul, sub_mul, map_sub]
  have hRHS_A : ∀ k : ℕ,
      PowerSeries.coeff k
        (((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 *
          Rseries W 0 * Rseries W 0) =
      if k < 2 then 0 else
        (∑ a ∈ Finset.range (k - 1),
          (Fintype.card Alph ^ a * (Fintype.card RuleIdx * r) *
            Fintype.card Alph ^ (k - 2 - a) : ℕ) : ℚ) := by
    intro k
    rw [mul_assoc, mul_assoc, ← map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ)
      (Fintype.card RuleIdx * r), PowerSeries.coeff_C_mul]
    have hX2 : PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℚ) ^ 2 * (Rseries W 0 * Rseries W 0)) =
        if k < 2 then 0 else PowerSeries.coeff (k - 2) (Rseries W 0 * Rseries W 0) := by
      rw [PowerSeries.coeff_mul]
      have hX2_coeff : ∀ i : ℕ, PowerSeries.coeff i ((PowerSeries.X : PowerSeries ℚ) ^ 2) =
          if i = 2 then 1 else 0 := fun i => PowerSeries.coeff_X_pow i 2
      by_cases hk : k < 2
      · rw [ite_eq_left hk]
        apply Finset.sum_eq_zero
        intro p hp
        have := Finset.mem_antidiagonal.mp hp
        rw [hX2_coeff, ite_eq_right (by omega), zero_mul]
      · rw [ite_eq_right hk]
        rw [Finset.sum_eq_single (2, k - 2)]
        · rw [hX2_coeff, ite_eq_left rfl, one_mul]
        · intro p hp hne
          rw [hX2_coeff, ite_eq_right]
          · ring
          · intro hp1
            apply hne
            have := Finset.mem_antidiagonal.mp hp
            ext <;> simp only at hp1 ⊢ <;> omega
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    rw [hX2]
    split_ifs with hk
    · simp
    · rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a (Rseries W 0) * PowerSeries.coeff b (Rseries W 0)) (k - 2)]
      simp_rw [coeff_Rseries, bigradedDim_zero]
      have hrange : (k - 2).succ = k - 1 := by omega
      rw [hrange, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  have hRHS_J : ∀ k : ℕ,
      PowerSeries.coeff k (coreCycleSeries W * Rseries W 0 * Rseries W 0) =
        ∑ a ∈ Finset.range (k + 1),
          ∑ d ∈ Finset.range (k - a + 1),
            ((Fintype.card Alph ^ a * coreCycleCoeff W d *
              Fintype.card Alph ^ (k - a - d) : ℕ) : ℚ) := by
    intro k
    have hcomm : coreCycleSeries W * Rseries W 0 * Rseries W 0 =
        Rseries W 0 * (coreCycleSeries W * Rseries W 0) := by ring
    rw [hcomm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (Rseries W 0) *
          PowerSeries.coeff b (coreCycleSeries W * Rseries W 0)) k]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun d b =>
        PowerSeries.coeff d (coreCycleSeries W) * PowerSeries.coeff b (Rseries W 0)) (k - a),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [coeff_Rseries, bigradedDim_zero, coeff_coreCycleSeries]
    push_cast
    ring
  rw [hRHS_A n, hRHS_J n]
  cases n with
  | zero =>
    simp [bigradedDim_one_zero, coreCycleCoeff_zero]
  | succ m =>
    cases m with
    | zero =>
      rw [bigradedDim_one_one, ite_eq_left (by omega), zero_sub]
      simp only [Nat.cast_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp [coreCycleCoeff_zero, coreCycleCoeff_one]
    | succ m' =>
      have hlt : ¬ (m' + 2 < 2) := by omega
      rw [ite_eq_right hlt]
      have hfinA :=
        finrank_oneMarkerHomogSubA (K := K) (Alph := Alph) (RuleIdx := RuleIdx) r (m' + 1)
      have hfinJ := finrank_oneMarkerKerHomog W hout (m' + 1)
      rw [ite_eq_right (Nat.succ_ne_zero m')] at hfinA hfinJ
      have hdim_sum := finrank_oneMarkerHomogSubA_split W (m' + 1)
      have hsub_nat : (bigradedDim W 1 (m' + 2) : ℚ) =
          (Module.finrank K (oneMarkerHomogSubA K Alph RuleIdx r (m' + 1)) : ℚ) -
            (Module.finrank K (oneMarkerKerHomog W (m' + 1)) : ℚ) := by
        have hq := congrArg (fun x : ℕ => (x : ℚ)) hdim_sum
        push_cast at hq
        linarith
      rw [hsub_nat, hfinA, hfinJ]
      have hm_eq1 : m' + 2 - 1 = m' + 1 := rfl
      have hm_eq2 : m' + 2 - 2 = m' := rfl
      have hm_eq3 : m' + 1 - 1 = m' := rfl
      have hm_eq4 : m' + 1 + 1 = m' + 2 := rfl
      have hm_eq5 : m' + 1 + 2 = m' + 2 + 1 := rfl
      rw [hm_eq1, hm_eq2, hm_eq3, hm_eq5]
      simp_rw [hm_eq4]
      push_cast
      rfl

private lemma evalWord_singleton_eq {K X : Type*} [CommSemiring K] (x : X) :
    evalWord (K := K) [x] = FreeAlgebra.ι K x := by
  unfold evalWord
  simp

private lemma homogPart_evalWord_loc {K X : Type*} [CommSemiring K] (n : ℕ) (w : List X) :
    homogPart n (evalWord (K := K) w) = if w.length = n then evalWord w else 0 := by
  rw [homogPart_eq_gradeProj, gradeProj_evalWord]

private lemma coeff_append_singleton_mul_ι_sum {K X : Type*} [CommSemiring K]
    [Fintype X] [DecidableEq X]
    (h : X → FreeAlgebra K X) (w : List X) (a : X) :
    coeff (w ++ [a]) (∑ b : X, h b * FreeAlgebra.ι K b) = coeff w (h a) := by
  classical
  rw [coeff_sum]
  rw [Finset.sum_eq_single a]
  · conv_lhs => rw [← sum_coeff_evalWord (h a), Finset.sum_mul, coeff_sum]
    conv_rhs => rw [← sum_coeff_evalWord (h a), coeff_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_assoc, ← evalWord_singleton_eq, ← evalWord_append, coeff_smul, coeff_smul,
      coeff_evalWord, coeff_evalWord]
    by_cases hw : FreeMonoid.toList u = w
    · rw [ite_eq_left hw, ite_eq_left (by rw [hw])]
    · rw [ite_eq_right hw, ite_eq_right (fun heq => hw (List.append_cancel_right heq))]
  · intro b _ hne
    conv_lhs => rw [← sum_coeff_evalWord (h b), Finset.sum_mul, coeff_sum]
    apply Finset.sum_eq_zero
    intro u _
    rw [smul_mul_assoc, ← evalWord_singleton_eq, ← evalWord_append, coeff_smul, coeff_evalWord, ite_eq_right]
    · simp
    · intro heq
      apply hne
      have hlast : (FreeMonoid.toList u ++ [b]).getLast? = (w ++ [a]).getLast? :=
        congrArg List.getLast? heq
      simp at hlast
      exact hlast
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

private lemma coeff_mul_inr_evalWord_loc {K α β : Type*} [CommSemiring K]
    {f : FreeAlgebra K (α ⊕ β)} (hf : gradeProj inrCount 1 f = f)
    {u : List (α ⊕ β)} (hu : inrCount u = 1) (b₀ b : β) (r₀ r : List (α ⊕ β)) :
    coeff (u ++ [Sum.inr b₀] ++ r₀) (f * (FreeAlgebra.ι K (Sum.inr b) * evalWord r)) =
      if b = b₀ ∧ r = r₀ then coeff u f else 0 := by
  rw [← evalWord_singleton_eq, ← evalWord_append, coeff_mul]
  have hlen : (u ++ [Sum.inr b₀] ++ r₀).length = u.length + 1 + r₀.length := by
    simp; omega
  rw [Finset.sum_eq_single u.length]
  · have ht : (u ++ [Sum.inr b₀] ++ r₀).take u.length = u := by
      rw [List.append_assoc]
      exact List.take_left
    have hd : (u ++ [Sum.inr b₀] ++ r₀).drop u.length = [Sum.inr b₀] ++ r₀ := by
      rw [List.append_assoc]
      exact List.drop_left
    rw [ht, hd, coeff_evalWord]
    by_cases hbr : b = b₀ ∧ r = r₀
    · rcases hbr with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right hbr, ite_eq_right, mul_zero]
      intro heq
      apply hbr
      have h' : Sum.inr b :: r = Sum.inr b₀ :: r₀ := by simpa using heq
      exact ⟨Sum.inr.inj (List.cons.inj h').1, (List.cons.inj h').2⟩
  · intro i hi hne
    have hi_le : i ≤ (u ++ [Sum.inr b₀] ++ r₀).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : (u ++ [Sum.inr b₀] ++ r₀).take i = u.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (le_of_lt hlt)]
      have hdrop : (u ++ [Sum.inr b₀] ++ r₀).drop i = u.drop i ++ ([Sum.inr b₀] ++ r₀) := by
        rw [List.append_assoc, List.drop_append_of_le_length (le_of_lt hlt)]
      cases hdi : u.drop i with
      | nil =>
        exfalso
        have := congrArg List.length hdi
        rw [List.length_drop, List.length_nil] at this
        omega
      | cons x xs =>
        cases x with
        | inl a =>
          rw [hdrop, hdi, coeff_evalWord, ite_eq_right, mul_zero]
          simp
        | inr b' =>
          have hzero : coeff ((u ++ [Sum.inr b₀] ++ r₀).take i) f = 0 := by
            by_contra hnz
            have hc := forall_of_gradeProj_eq_self hf _ hnz
            rw [htake] at hc
            have hsum := congrArg inrCount (List.take_append_drop i u)
            rw [inrCount_append, hdi, inrCount_inr, hc, hu] at hsum
            omega
          rw [hzero, zero_mul]
    · have hzero : coeff ((u ++ [Sum.inr b₀] ++ r₀).take i) f = 0 := by
        by_contra hnz
        have hc := forall_of_gradeProj_eq_self hf _ hnz
        have hi_ge : (u ++ [Sum.inr b₀]).length ≤ i := by simp; omega
        have hdrop_eq : (u ++ [Sum.inr b₀] ++ r₀).drop i =
            r₀.drop (i - (u.length + 1)) := by
          rw [List.drop_append, List.drop_eq_nil_of_le hi_ge, List.nil_append]
          simp
        have hsum := congrArg inrCount (List.take_append_drop (i - (u.length + 1)) r₀)
        have hc' : inrCount (u ++ [Sum.inr b₀] ++ r₀) =
            inrCount ((u ++ [Sum.inr b₀] ++ r₀).take i) +
            inrCount ((u ++ [Sum.inr b₀] ++ r₀).drop i) := by
          rw [← inrCount_append, List.take_append_drop]
        rw [inrCount_append, inrCount_append, inrCount_inr, inrCount_nil, hu, hc, hdrop_eq] at hc'
        have hle : inrCount (r₀.drop (i - (u.length + 1))) ≤ inrCount r₀ := by
          rw [inrCount_append] at hsum
          omega
        omega
      rw [hzero, zero_mul]
  · intro hnot
    exfalso
    apply hnot
    exact Finset.mem_range.mpr (by omega)

private lemma mem_bigraded_mul_embedTapeB {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) {k m d : ℕ}
    {y : FreeAlgebra K (Alph ⊕ (Z × Fin r))} (hy : y ∈ bigradedSubmodule W k m)
    {s : FreeAlgebra K Alph} (hs : homogPart d s = s) :
    y * embedTapeB s ∈ bigradedSubmodule W k (m + d) :=
  ⟨Subalgebra.mul_mem _ hy.1 (by rw [← evalHom_range_eq_subalgebra W]; exact ⟨embedTapeA s, evalHom_embedTapeA W s⟩),
   markerPartB_mul_of_add (Nat.add_zero k) hy.2.1 (markerPartB_embedTapeB s),
   homogPart_mul_of_add rfl hy.2.2 (by rw [homogPart_embedTapeB, hs])⟩

noncomputable def prevSpan {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    Submodule K (bigradedSubmodule W 1 d) :=
  Submodule.span K
    { z : bigradedSubmodule W 1 d |
      ∃ (m : ℕ) (_hm : m < d) (y : bigradedSubmodule W 1 m) (s : FreeAlgebra K Alph),
        homogPart (d - m) s = s ∧ z.1 = y.1 * embedTapeB s }

noncomputable def basisCompSub {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    Submodule K (bigradedSubmodule W 1 d) :=
  Classical.choose (exists_isCompl (prevSpan W d))

private lemma basisCompSub_isCompl {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    IsCompl (prevSpan W d) (basisCompSub W d) :=
  Classical.choose_spec (exists_isCompl (prevSpan W d))

noncomputable def basisComplement {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    Submodule K (FreeAlgebra K (Alph ⊕ (Z × Fin r))) :=
  (basisCompSub W d).map (bigradedSubmodule W 1 d).subtype

private lemma basisComplement_le {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    basisComplement W d ≤ bigradedSubmodule W 1 d := by
  rintro x ⟨z, _, rfl⟩
  exact z.2

private lemma mem_basisComplement_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ)
    (z : bigradedSubmodule W 1 d) :
    z.1 ∈ basisComplement W d ↔ z ∈ basisCompSub W d := by
  rw [basisComplement, Submodule.mem_map]
  constructor
  · rintro ⟨z', hz', hEq⟩
    have : z' = z := Subtype.ext hEq
    subst this; exact hz'
  · intro hz
    exact ⟨z, hz, rfl⟩

private instance basisComplement_finiteDimensional {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    FiniteDimensional K (basisComplement W d) :=
  Module.Finite.of_injective (Submodule.inclusion (basisComplement_le W d))
    (Submodule.inclusion_injective _)

private noncomputable def basisV {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :=
  Module.finBasis K (basisComplement W d)

private noncomputable def vVec {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ)
    (i : Fin (Module.finrank K (basisComplement W d))) :
    FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  (basisV W d i).1

private lemma vVec_mem {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ)
    (i : Fin (Module.finrank K (basisComplement W d))) :
    vVec W d i ∈ bigradedSubmodule W 1 d :=
  basisComplement_le W d (basisV W d i).2

private lemma graded_rightS_span {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    ∀ (n : ℕ) (y : bigradedSubmodule W 1 n),
      ∃ s : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph,
        (∀ d i, homogPart (n - d.1) (s d i) = s d i) ∧
        y.1 = ∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y
    let SRep : Submodule K (bigradedSubmodule W 1 n) :=
      { carrier := { z : bigradedSubmodule W 1 n |
          ∃ s : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph,
            (∀ d i, homogPart (n - d.1) (s d i) = s d i) ∧
            z.1 = ∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i) }
        zero_mem' := ⟨fun _ _ => 0, fun _ _ => homogPart_zero _, by simp⟩
        add_mem' := by
          rintro a b ⟨sa, hsa, ha_eq⟩ ⟨sb, hsb, hb_eq⟩
          refine ⟨fun d i => sa d i + sb d i,
            fun d i => by rw [homogPart_add, hsa d i, hsb d i], ?_⟩
          rw [Submodule.coe_add, ha_eq, hb_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, mul_add]
        smul_mem' := by
          rintro c a ⟨sa, hsa, ha_eq⟩
          refine ⟨fun d i => c • sa d i,
            fun d i => by rw [homogPart_smul, hsa d i], ?_⟩
          rw [Submodule.coe_smul, ha_eq, Finset.smul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, mul_smul_comm] }
    have hprev_le : prevSpan W n ≤ SRep := by
      rw [prevSpan, Submodule.span_le]
      rintro z ⟨m, hm, ym, sm, hsm, hz⟩
      obtain ⟨s', hs', hym⟩ := ih m hm ym
      let s : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph :=
        fun d i => if h : d.1 < m + 1 then s' ⟨d.1, h⟩ i * sm else 0
      refine ⟨s, fun d i => ?_, ?_⟩
      · dsimp only [s]
        split_ifs with hd
        · have hsub : (m - d.1) + (n - m) = n - d.1 := by omega
          exact homogPart_mul_of_add hsub (hs' ⟨d.1, hd⟩ i) hsm
        · exact homogPart_zero _
      · rw [hz, hym, Finset.sum_mul]
        have hsplit : (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i)) =
            ∑ d : Fin (m + 1), ∑ i, vVec W d.1 i * embedTapeB (s' d i * sm) := by
          have hle_nm : m + 1 ≤ n + 1 := by omega
          rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hle_nm))
            (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hle_nm hab)]
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only [Fin.val_castLE]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [s, Fin.val_castLE, dite_eq_left d.2]
          · intro d _ hnot
            apply Finset.sum_eq_zero
            intro i _
            have hnot_lt : ¬ d.1 < m + 1 := by
              intro hlt
              exact hnot (Finset.mem_image.mpr ⟨⟨d.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            dsimp only [s]
            rw [dite_eq_right hnot_lt, map_zero, mul_zero]
        rw [hsplit]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc]
    have hV_le : basisCompSub W n ≤ SRep := by
      intro z hz
      let zV : basisComplement W n := ⟨z.1, (mem_basisComplement_iff W n z).mpr hz⟩
      let c := (basisV W n).repr zV
      have hz_eq : z.1 = ∑ i, c i • vVec W n i := by
        have h := congrArg Subtype.val ((basisV W n).sum_repr zV)
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, vVec, c, zV] using h.symm
      let s : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph :=
        fun d i => if h : d.1 = n then c (i.cast (by rw [h])) • 1 else 0
      refine ⟨s, fun d i => ?_, ?_⟩
      · dsimp only [s]
        split_ifs with hd
        · have hsub : n - d.1 = 0 := by omega
          rw [hsub, homogPart_smul]
          congr 1
          change homogPart 0 (evalWord ([] : List Alph)) = evalWord []
          simp [homogPart_evalWord_loc]
        · exact homogPart_zero _
      · rw [hz_eq, Finset.sum_eq_single (Fin.last n)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have heq : (Fin.last n).1 = n := Fin.val_last n
          simp only [s, dite_eq_left heq, map_smul, map_one, mul_smul_comm, mul_one]
          rfl
        · intro d _ hne
          apply Finset.sum_eq_zero
          intro i _
          have hne' : d.1 ≠ n := fun h => hne (Fin.ext h)
          simp [s, hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have htop : prevSpan W n ⊔ basisCompSub W n ≤ SRep := sup_le hprev_le hV_le
    rw [(basisCompSub_isCompl W n).sup_eq_top] at htop
    exact htop Submodule.mem_top

private lemma graded_rightS_indep {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    ∀ (n : ℕ)
      (s : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph),
      (∀ d i, homogPart (n - d.1) (s d i) = s d i) →
      (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i) = 0) →
      ∀ d i, s d i = 0 := by
  intro n
  induction n with
  | zero =>
    intro s _ _ d i
    have hbot : bigradedSubmodule W 1 0 = ⊥ := bigradedSubmodule_eq_bot_of_lt W Nat.zero_lt_one
    have hfin0 : Module.finrank K (basisComplement W 0) = 0 := by
      have hsub : basisComplement W 0 = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        rw [← hbot]
        exact basisComplement_le W 0 hz
      rw [hsub, finrank_bot]
    have hd0 : d.1 = 0 := Nat.lt_one_iff.mp d.2
    exfalso
    have hi : i.1 < Module.finrank K (basisComplement W d.1) := i.2
    have hfin_d : Module.finrank K (basisComplement W d.1) = 0 := by rw [hd0]; exact hfin0
    omega
  | succ m ih =>
    intro s hs hsum
    have hsum_split :
        (∑ d : Fin (m + 1), ∑ i, vVec W d.1 i * embedTapeB (s d.castSucc i)) +
          (∑ i, vVec W (m + 1) i * embedTapeB (s (Fin.last (m + 1)) i)) = 0 := by
      simpa [Fin.sum_univ_castSucc] using hsum
    let c : Fin (Module.finrank K (basisComplement W (m + 1))) → K :=
      fun i => coeff [] (s (Fin.last (m + 1)) i)
    have hs_last : ∀ i, s (Fin.last (m + 1)) i = c i • 1 := by
      intro i
      have h0 := hs (Fin.last (m + 1)) i
      simp only [Fin.val_last, Nat.sub_self] at h0
      apply ext_coeff
      intro w
      rw [coeff_smul, coeff_one]
      by_cases hw : w = []
      · subst hw; simp [c]
      · have hzero : coeff w (s (Fin.last (m + 1)) i) = 0 := by
          by_contra hnz
          exact hw (List.eq_nil_of_length_eq_zero (forall_len_of_homogPart_eq_self h0 w hnz))
        simp [hw, hzero]
    let vSub : Fin (Module.finrank K (basisComplement W (m + 1))) → bigradedSubmodule W 1 (m + 1) :=
      fun i => ⟨vVec W (m + 1) i, vVec_mem W (m + 1) i⟩
    have hlast_mem : (∑ i, c i • vSub i) ∈ basisCompSub W (m + 1) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact (mem_basisComplement_iff W (m + 1) (vSub i)).mp (basisV W (m + 1) i).2
    let hm_prev : ∀ (d : Fin (m + 1)) (i : Fin (Module.finrank K (basisComplement W d.1))),
        vVec W d.1 i * embedTapeB (s d.castSucc i) ∈ bigradedSubmodule W 1 (m + 1) := by
      intro d i
      have hsub : d.1 + (m + 1 - d.1) = m + 1 := by omega
      have hm := mem_bigraded_mul_embedTapeB W (vVec_mem W d.1 i) (hs d.castSucc i)
      dsimp only [Fin.val_castSucc] at hm
      rwa [hsub] at hm
    have hprev_mem : (∑ d : Fin (m + 1), ∑ i,
        (⟨vVec W d.1 i * embedTapeB (s d.castSucc i), hm_prev d i⟩ :
          bigradedSubmodule W 1 (m + 1))) ∈ prevSpan W (m + 1) := by
      refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
      exact ⟨d.1, by omega, ⟨vVec W d.1 i, vVec_mem W d.1 i⟩, s d.castSucc i, hs d.castSucc i, rfl⟩
    have hneg_eq : (∑ i, c i • vSub i) =
        -(∑ d : Fin (m + 1), ∑ i,
          (⟨vVec W d.1 i * embedTapeB (s d.castSucc i), hm_prev d i⟩ :
            bigradedSubmodule W 1 (m + 1))) := by
      ext1
      have h1 : (∑ i, c i • vSub i).1 =
          ∑ i, vVec W (m + 1) i * embedTapeB (s (Fin.last (m + 1)) i) := by
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, vSub]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs_last i, map_smul, map_one, mul_smul_comm, mul_one]
      have h2 : (-(∑ d : Fin (m + 1), ∑ i,
          (⟨vVec W d.1 i * embedTapeB (s d.castSucc i), hm_prev d i⟩ :
            bigradedSubmodule W 1 (m + 1)))).1 =
          -(∑ d : Fin (m + 1), ∑ i, vVec W d.1 i * embedTapeB (s d.castSucc i)) := by
        simp [AddSubmonoidClass.coe_finsetSum]
      rw [h1, h2]
      exact eq_neg_of_add_eq_zero_right hsum_split
    have hlast_zero_mem : (∑ i, c i • vSub i) = 0 := by
      have hmem_neg : (∑ i, c i • vSub i) ∈ prevSpan W (m + 1) := by
        rw [hneg_eq]; exact Submodule.neg_mem _ hprev_mem
      exact (Submodule.disjoint_def.mp (basisCompSub_isCompl W (m + 1)).disjoint) _ hmem_neg hlast_mem
    have hc_zero : ∀ i, c i = 0 := by
      have hV0 : (∑ i, c i • basisV W (m + 1) i) = 0 := by
        ext1
        have hval : (∑ i, c i • basisV W (m + 1) i).1 = (∑ i, c i • vSub i).1 := by
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, vSub, vVec]
        rw [hval, hlast_zero_mem, Submodule.coe_zero, Submodule.coe_zero]
      intro i
      have hrepr := congrArg (fun x => (basisV W (m + 1)).repr x i) hV0
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, map_zero, FunLike.coe_zero, Pi.zero_apply] at hrepr
      simpa using hrepr
    have hs_last_zero : ∀ i, s (Fin.last (m + 1)) i = 0 := fun i => by
      rw [hs_last i, hc_zero i, zero_smul]
    have hprev_sum0 : (∑ d : Fin (m + 1), ∑ i, vVec W d.1 i * embedTapeB (s d.castSucc i)) = 0 := by
      have hlast0 : (∑ i, vVec W (m + 1) i * embedTapeB (s (Fin.last (m + 1)) i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hs_last_zero i, map_zero, mul_zero]
      rwa [hlast0, add_zero] at hsum_split
    let stripLastTape (a : Alph) (f : FreeAlgebra K Alph) : FreeAlgebra K Alph :=
      ∑ w ∈ (toMA f).coeff.support with w.toList.getLast? = some a,
        (toMA f).coeff w • evalWord w.toList.dropLast
    have hstrip_hom : ∀ (a : Alph) (d : Fin (m + 1)) (i),
        homogPart (m - d.1) (stripLastTape a (s d.castSucc i)) = stripLastTape a (s d.castSucc i) := by
      intro a d i
      apply homogPart_eq_self_of_forall_len
      intro u hu
      rw [coeff_sum] at hu
      obtain ⟨w, hw_mem, hw_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have hw_supp := (Finset.mem_filter.mp hw_mem).1
      have hw_len : (FreeMonoid.toList w).length = m + 1 - d.1 :=
        forall_len_of_homogPart_eq_self (hs d.castSucc i) _
          (by simpa [coeff] using Finsupp.mem_support_iff.mp hw_supp)
      rw [coeff_smul, coeff_evalWord] at hw_nz
      split_ifs at hw_nz with heq
      · subst heq
        rw [List.length_dropLast, hw_len]
        have hd_le : d.1 ≤ m := Nat.lt_succ_iff.mp d.2
        omega
      · simp at hw_nz
    have hstrip_recon : ∀ (d : Fin (m + 1)) (i),
        (∑ a : Alph, stripLastTape a (s d.castSucc i) * FreeAlgebra.ι K a) = s d.castSucc i := by
      intro d i
      conv_rhs => rw [← sum_coeff_evalWord (s d.castSucc i)]
      simp_rw [stripLastTape, Finset.sum_mul, smul_mul_assoc, ← evalWord_singleton_eq, ← evalWord_append]
      have hrew : (∑ a : Alph,
          ∑ w ∈ (toMA (s d.castSucc i)).coeff.support.filter (fun w => w.toList.getLast? = some a),
            (toMA (s d.castSucc i)).coeff w • evalWord (K := K) (w.toList.dropLast ++ [a])) =
          ∑ a : Alph,
          ∑ w ∈ (toMA (s d.castSucc i)).coeff.support.filter (fun w => w.toList.getLast? = some a),
            (toMA (s d.castSucc i)).coeff w • evalWord (K := K) w.toList := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w hw_filt => ?_
        have hw_supp := (Finset.mem_filter.mp hw_filt).1
        have ha_eq := (Finset.mem_filter.mp hw_filt).2
        have hlen : (FreeMonoid.toList w).length = m + 1 - d.1 :=
          forall_len_of_homogPart_eq_self (hs d.castSucc i) _
            (by simpa [coeff] using Finsupp.mem_support_iff.mp hw_supp)
        have hne : FreeMonoid.toList w ≠ [] := by
          intro h0
          rw [h0] at hlen
          simp only [List.length_nil] at hlen
          have hd_lt := d.2
          omega
        have hlast_eq : (FreeMonoid.toList w).getLast hne = a := by
          rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne]
          exact ha_eq
        rw [← hlast_eq, List.dropLast_append_getLast hne]
      rw [hrew, ← Finset.sum_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨a, hw, _⟩; exact hw
        · intro hw
          have hlen : (FreeMonoid.toList w).length = m + 1 - d.1 :=
            forall_len_of_homogPart_eq_self (hs d.castSucc i) _
              (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
          have hne : FreeMonoid.toList w ≠ [] := by
            intro h0
            rw [h0] at hlen
            simp only [List.length_nil] at hlen
            have hd_lt := d.2
            omega
          cases hgl : (FreeMonoid.toList w).getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
          | some a => exact ⟨a, hw, rfl⟩
      · intro a _ b _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hwa hwb
        have ha := (Finset.mem_filter.mp hwa).2
        have hb := (Finset.mem_filter.mp hwb).2
        exact hne (Option.some.inj (ha.symm.trans hb))
    have hfactor : ∀ a : Alph,
        (∑ d : Fin (m + 1), ∑ i, vVec W d.1 i * embedTapeB (stripLastTape a (s d.castSucc i))) = 0 := by
      let H : Alph ⊕ (Z × Fin r) → FreeAlgebra K (Alph ⊕ (Z × Fin r)) := fun x =>
        match x with
        | Sum.inl a => ∑ d : Fin (m + 1), ∑ i,
            vVec W d.1 i * embedTapeB (stripLastTape a (s d.castSucc i))
        | Sum.inr _ => 0
      have hH_sum : (∑ x : Alph ⊕ (Z × Fin r), H x * FreeAlgebra.ι K x) = 0 := by
        have hsum_inl : (∑ x : Alph ⊕ (Z × Fin r), H x * FreeAlgebra.ι K x) =
            ∑ a : Alph, H (Sum.inl a) * FreeAlgebra.ι K (Sum.inl a) := by
          rw [Fintype.sum_sum_type]
          have h0 : (∑ b : Z × Fin r, H (Sum.inr b) * FreeAlgebra.ι K (Sum.inr b)) = 0 := by
            simp [H]
          rw [h0, add_zero]
        rw [hsum_inl]
        have hswap : (∑ a : Alph, H (Sum.inl a) * FreeAlgebra.ι K (Sum.inl a)) =
            ∑ d : Fin (m + 1), ∑ i, vVec W d.1 i * embedTapeB (s d.castSucc i) := by
          simp_rw [H, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          conv_rhs => rw [← hstrip_recon d i, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul]
          congr 1
          rw [← evalWord_singleton_eq (K := K) a, embedTapeB_evalWord, List.map_singleton,
            evalWord_singleton_eq]
        rw [hswap, hprev_sum0]
      intro a
      apply ext_coeff
      intro w
      rw [coeff_zero]
      have hc := congrArg (coeff (w ++ [Sum.inl a])) hH_sum
      rw [coeff_append_singleton_mul_ι_sum H w (Sum.inl a), coeff_zero] at hc
      exact hc
    have hstrip_zero : ∀ a (d : Fin (m + 1)) i, stripLastTape a (s d.castSucc i) = 0 :=
      fun a => ih (fun d i => stripLastTape a (s d.castSucc i)) (hstrip_hom a) (hfactor a)
    intro d i
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp d.2) with hlast | hlt
    · have hd_eq : d = Fin.last (m + 1) := Fin.ext hlast
      subst hd_eq
      exact hs_last_zero i
    · have hzero_sub : ∀ (d' : Fin (m + 1)) (j : Fin (Module.finrank K (basisComplement W d'.1))),
          s d'.castSucc j = 0 := by
        intro d' j
        rw [← hstrip_recon d' j]
        apply Finset.sum_eq_zero
        intro a _
        rw [hstrip_zero a d' j, zero_mul]
      rcases d with ⟨dv, hdv⟩
      exact hzero_sub ⟨dv, hlt⟩ i

private lemma rightS_indep {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (N : ℕ)
    (s : (d : Fin (N + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph)
    (hsum : ∑ d : Fin (N + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i) = 0) :
    ∀ d i, s d i = 0 := by
  have hhom : ∀ n : ℕ,
      ∀ d : Fin (N + 1), ∀ i, d.1 ≤ n → homogPart (n - d.1) (s d i) = 0 := by
    intro n
    let s' : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph :=
      fun d i => if h : d.1 ≤ N then homogPart (n - d.1) (s ⟨d.1, Nat.lt_succ_of_le h⟩ i) else 0
    have hs'_hom : ∀ d i, homogPart (n - d.1) (s' d i) = s' d i := fun d i => by
      dsimp only [s']
      split_ifs
      · exact homogPart_idem _ _
      · exact homogPart_zero _
    have hs'_sum : (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s' d i)) = 0 := by
      have h0 := congrArg (homogPart n) hsum
      rw [homogPart_zero, homogPart_sum] at h0
      rw [← h0]
      have hterm : ∀ (d : Fin (N + 1)) (i),
          homogPart n (vVec W d.1 i * embedTapeB (s d i)) =
            if h : d.1 ≤ n then
              vVec W d.1 i * embedTapeB (homogPart (n - d.1) (s d i))
            else 0 := by
        intro d i
        split_ifs with hdn
        · have hv_hom := (vVec_mem W d.1 i).2.2
          have hrest : homogPart n (vVec W d.1 i * embedTapeB (s d i)) =
              vVec W d.1 i * embedTapeB (homogPart (n - d.1) (s d i)) := by
            conv_lhs =>
              rw [← sum_coeff_evalWord (s d i), map_sum, Finset.mul_sum, homogPart_sum]
            conv_rhs =>
              rw [← sum_coeff_evalWord (s d i), homogPart_sum, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [map_smul, mul_smul_comm, homogPart_smul, homogPart_smul, map_smul,
              mul_smul_comm, embedTapeB_evalWord, homogPart_evalWord_loc]
            split_ifs with hw
            · have hwg' : homogPart (n - d.1)
                  (evalWord (K := K) (w.toList.map (Sum.inl : Alph → Alph ⊕ Z × Fin r))) =
                  evalWord (w.toList.map (Sum.inl : Alph → Alph ⊕ Z × Fin r)) := by
                rw [homogPart_evalWord_loc, ite_eq_left (by simp [hw])]
              rw [homogPart_mul_of_add (by omega) hv_hom hwg', embedTapeB_evalWord]
            · rw [map_zero, mul_zero, smul_zero]
              suffices h0 : homogPart n
                  (vVec W d.1 i * evalWord (K := K) (w.toList.map (Sum.inl : Alph → Alph ⊕ Z × Fin r))) = 0 by
                rw [h0, smul_zero]
              apply ext_coeff
              intro u
              rw [coeff_homogPart, coeff_zero]
              split_ifs with hu
              · by_contra hnz
                rw [coeff_mul] at hnz
                obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
                have h1 := forall_len_of_homogPart_eq_self hv_hom _ (left_ne_zero_of_mul hj)
                have h2 := right_ne_zero_of_mul hj
                rw [coeff_evalWord] at h2
                split_ifs at h2 with heq
                · have hlen_u := congrArg List.length (List.take_append_drop j u)
                  rw [List.length_append, h1, ← heq, List.length_map, hu] at hlen_u
                  omega
                · exact h2 rfl
              · rfl
          exact hrest
        · apply ext_coeff
          intro u
          rw [coeff_homogPart, coeff_zero]
          split_ifs with hu
          · by_contra hnz
            rw [coeff_mul] at hnz
            obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
            have h1 := forall_len_of_homogPart_eq_self (vVec_mem W d.1 i).2.2 _ (left_ne_zero_of_mul hj)
            have hle : (u.take j).length ≤ u.length := by simp
            omega
          · rfl
      simp_rw [homogPart_sum, hterm]
      let M := min N n + 1
      have hM1 : M ≤ n + 1 := by omega
      have hM2 : M ≤ N + 1 := by omega
      have hL : (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s' d i)) =
          ∑ d : Fin M, ∑ i, vVec W d.1 i * embedTapeB (homogPart (n - d.1) (s ⟨d.1, by omega⟩ i)) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hM1)) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hM1 hab)]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
          have hdn : d.1 ≤ N := by omega
          simp [s', hdn]
        · intro d _ hnot
          apply Finset.sum_eq_zero
          intro i _
          have hgt : N < d.1 := by
            by_contra hle
            exact hnot (Finset.mem_image.mpr ⟨⟨d.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [s', Nat.not_le_of_lt hgt]
      have hR : (∑ d : Fin (N + 1), ∑ i,
          if h : d.1 ≤ n then vVec W d.1 i * embedTapeB (homogPart (n - d.1) (s d i)) else 0) =
          ∑ d : Fin M, ∑ i, vVec W d.1 i * embedTapeB (homogPart (n - d.1) (s ⟨d.1, by omega⟩ i)) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hM2)) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hM2 hab)]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [Fin.val_castLE]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdn : d.1 ≤ n := by omega
          rw [dite_eq_left hdn]
          rfl
        · intro d _ hnot
          apply Finset.sum_eq_zero
          intro i _
          have hgt : ¬ d.1 ≤ n := fun hle =>
            hnot (Finset.mem_image.mpr ⟨⟨d.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hgt]
      rw [hL, hR]
    have hind := graded_rightS_indep W n s' hs'_hom hs'_sum
    intro d i hdn
    have hdi := hind ⟨d.1, Nat.lt_succ_of_le hdn⟩ i
    simpa [s', Nat.lt_succ_iff.mp d.2] using hdi
  intro d i
  apply ext_coeff
  intro w
  rw [coeff_zero]
  have h1 := hhom (d.1 + w.length) d i (Nat.le_add_right _ _)
  have hc := congrArg (coeff w) h1
  rw [coeff_homogPart, Nat.add_sub_cancel_left, ite_eq_left rfl, coeff_zero] at hc
  exact hc

private lemma takeWhile_inl_append {Alph β : Type*} :
    ∀ (u : List Alph) (b : β) (r' : List (Alph ⊕ β)),
      (u.map Sum.inl ++ [Sum.inr b] ++ r').takeWhile
        (Sum.elim (fun _ => true) (fun _ => false)) = u.map Sum.inl
  | [], _, _ => by simp
  | a :: u, b, r' => by
    rw [List.map_cons, List.cons_append, List.cons_append, List.takeWhile_cons]
    simp only [Sum.elim_inl]
    exact congrArg (Sum.inl a :: ·) (takeWhile_inl_append u b r')

private lemma filterMap_inl_map {Alph β : Type*} :
    ∀ (u : List Alph),
      (u.map (Sum.inl : Alph → Alph ⊕ β)).filterMap
        (Sum.elim some (fun _ => none)) = u
  | [] => by simp
  | a :: u => by simp [filterMap_inl_map u]

private noncomputable def stepEquiv {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k n : ℕ) :
    ((d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) →
      bigradedSubmodule W k (n - d.1)) ≃ₗ[K] bigradedSubmodule W (k + 1) n := by
  let toF : ((d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) →
        bigradedSubmodule W k (n - d.1)) →ₗ[K] bigradedSubmodule W (k + 1) n :=
    { toFun := fun f =>
        ⟨∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * (f d i).1,
         ⟨Subalgebra.sum_mem _ fun d _ => Subalgebra.sum_mem _ fun i _ =>
            Subalgebra.mul_mem _ (vVec_mem W d.1 i).1 (f d i).2.1,
          by rw [map_sum]
             refine Finset.sum_congr rfl fun d _ => ?_
             rw [map_sum]
             refine Finset.sum_congr rfl fun i _ => ?_
             exact markerPartB_mul_of_add (Nat.add_comm 1 k)
               (vVec_mem W d.1 i).2.1 (f d i).2.2.1,
          by rw [homogPart_sum]
             refine Finset.sum_congr rfl fun d _ => ?_
             rw [homogPart_sum]
             refine Finset.sum_congr rfl fun i _ => ?_
             exact homogPart_mul_of_add (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp d.2))
               (vVec_mem W d.1 i).2.2 (f d i).2.2.2⟩⟩
      map_add' := fun f₁ f₂ => by
        ext1
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext1
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum] }
  have hinj : Function.Injective toF := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hf0 : (toF f).1 = 0 := congrArg Subtype.val hf
    change (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * (f d i).1) = 0 at hf0
    cases k with
    | zero =>
      choose s hs using fun d i => exists_embedTapeB_of_markerPartB_zero (f d i).2.2.1
      have hsum_s : (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i)) = 0 := by
        simpa only [← hs] using hf0
      have hs0 := rightS_indep W n s hsum_s
      funext d i
      apply Subtype.ext
      rw [← hs d i, hs0 d i, map_zero]
      rfl
    | succ k' =>
      by_contra hne
      have hex : ∃ d₀ i₀, (f d₀ i₀).1 ≠ 0 := by
        by_contra hno
        apply hne
        funext d i
        apply Subtype.ext
        by_contra hdi
        exact hno ⟨d, i, fun h => hdi (by rw [h]; rfl)⟩
      rcases hex with ⟨d₀, i₀, hnz⟩
      have hex_w : ∃ w, coeff w (f d₀ i₀).1 ≠ 0 := by
        by_contra hno
        apply hnz
        apply ext_coeff
        intro w
        by_contra hcw
        exact hno ⟨w, by simpa only [coeff_zero] using hcw⟩
      rcases hex_w with ⟨w₀, hw₀⟩
      have hinr_w₀ : inrCount w₀ = k' + 1 :=
        forall_of_gradeProj_eq_self (f d₀ i₀).2.2.1 w₀ hw₀
      have hpos : 0 < inrCount w₀ := by omega
      rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
        ⟨⟨u₀, b₀, r₀⟩, hsp₀⟩
      have hw₀_eq : w₀ = u₀.map Sum.inl ++ [Sum.inr b₀] ++ r₀ :=
        (splitFirstInr_eq_some_iff w₀ u₀ b₀ r₀).mp hsp₀.symm
      have htake_filt : ∀ (u : List Alph) (b : Z × Fin r) (r' : List (Alph ⊕ Z × Fin r)),
          ((u.map Sum.inl ++ [Sum.inr b] ++ r').takeWhile
              (Sum.elim (fun _ => true) (fun _ => false))).filterMap
            (Sum.elim some (fun _ => none)) = u := by
        intro u b r'
        rw [takeWhile_inl_append, filterMap_inl_map]
      let s : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) → FreeAlgebra K Alph :=
        fun d i => ∑ w ∈ (toMA (f d i).1).coeff.support with
            ∃ u : List Alph, w.toList = u.map Sum.inl ++ [Sum.inr b₀] ++ r₀,
          (toMA (f d i).1).coeff w •
            evalWord ((w.toList.takeWhile (Sum.elim (fun _ => true) (fun _ => false))).filterMap
              (Sum.elim some (fun _ => none)))
      have hterm_coeff : ∀ (d : Fin (n + 1)) (i) (w_pref : List (Alph ⊕ Z × Fin r)),
          inrCount w_pref = 1 →
          coeff (w_pref ++ [Sum.inr b₀] ++ r₀) (vVec W d.1 i * (f d i).1) =
            coeff w_pref (vVec W d.1 i * embedTapeB (s d i)) := by
        intro d i w_pref hw_pref
        conv_lhs => rw [← sum_coeff_evalWord (f d i).1, Finset.mul_sum, coeff_sum]
        conv_rhs => simp only [s, map_sum, Finset.mul_sum, coeff_sum]
        rw [← Finset.sum_subset (s₁ := (toMA (f d i).1).coeff.support.filter
            (fun w => ∃ u : List Alph, w.toList = u.map Sum.inl ++ [Sum.inr b₀] ++ r₀))
            (Finset.filter_subset _ _)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu_eq⟩
          rw [hu_eq, htake_filt u b₀ r₀, map_smul, mul_smul_comm, mul_smul_comm, coeff_smul,
            coeff_smul]
          congr 1
          rw [show u.map Sum.inl ++ [Sum.inr b₀] ++ r₀ = u.map Sum.inl ++ ([Sum.inr b₀] ++ r₀) from
              List.append_assoc _ _ _,
            evalWord_append, evalWord_append, evalWord_singleton_eq, ← mul_assoc,
            ← embedTapeB_evalWord]
          have hv1 : gradeProj inrCount 1 (vVec W d.1 i * embedTapeB (evalWord u)) =
              vVec W d.1 i * embedTapeB (evalWord u) :=
            markerPartB_mul_of_add rfl (vVec_mem W d.1 i).2.1 (markerPartB_embedTapeB _)
          rw [coeff_mul_inr_evalWord_loc hv1 hw_pref b₀ b₀ r₀ r₀, ite_eq_left ⟨rfl, rfl⟩]
        · intro w hw hnot
          have hinr_w : inrCount w.toList = k' + 1 :=
            forall_of_gradeProj_eq_self (f d i).2.2.1 _
              (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
          have hpos_w : 0 < inrCount w.toList := by omega
          rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos_w) with
            ⟨⟨u, b, r'⟩, hsp⟩
          have hw_eq : w.toList = u.map Sum.inl ++ [Sum.inr b] ++ r' :=
            (splitFirstInr_eq_some_iff w.toList u b r').mp hsp.symm
          have hbr_ne : ¬ (b = b₀ ∧ r' = r₀) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (Finset.mem_filter.mpr ⟨hw, ⟨u, hw_eq⟩⟩)
          rw [mul_smul_comm, coeff_smul, hw_eq,
            show u.map Sum.inl ++ [Sum.inr b] ++ r' = u.map Sum.inl ++ ([Sum.inr b] ++ r') from
              List.append_assoc _ _ _,
            evalWord_append, evalWord_append, evalWord_singleton_eq, ← mul_assoc,
            ← embedTapeB_evalWord]
          have hv1 : gradeProj inrCount 1 (vVec W d.1 i * embedTapeB (evalWord u)) =
              vVec W d.1 i * embedTapeB (evalWord u) :=
            markerPartB_mul_of_add rfl (vVec_mem W d.1 i).2.1 (markerPartB_embedTapeB _)
          rw [coeff_mul_inr_evalWord_loc hv1 hw_pref b₀ b r₀ r', ite_eq_right hbr_ne, mul_zero]
      have hS_zero : (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * embedTapeB (s d i)) = 0 := by
        apply ext_coeff
        intro w_pref
        rw [coeff_zero]
        by_cases hw1 : inrCount w_pref = 1
        · have hc0 := congrArg (coeff (w_pref ++ [Sum.inr b₀] ++ r₀)) hf0
          rw [coeff_zero, coeff_sum] at hc0
          simp_rw [coeff_sum, hterm_coeff _ _ w_pref hw1] at hc0
          simpa only [coeff_sum] using hc0
        · by_contra hnz
          rw [coeff_sum] at hnz
          obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          rw [coeff_sum] at hd
          obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
          have hm1 : markerPartB 1 (vVec W d.1 i * embedTapeB (s d i)) =
              vVec W d.1 i * embedTapeB (s d i) :=
            markerPartB_mul_of_add rfl (vVec_mem W d.1 i).2.1 (markerPartB_embedTapeB _)
          exact hw1 (forall_of_gradeProj_eq_self hm1 w_pref hi)
      have hs0 := rightS_indep W n s hS_zero
      have hcoeff_u0 : coeff u₀ (s d₀ i₀) = coeff w₀ (f d₀ i₀).1 := by
        simp only [s, coeff_sum]
        have hw₀_supp : FreeMonoid.ofList w₀ ∈ (toMA (f d₀ i₀).1).coeff.support :=
          Finsupp.mem_support_iff.mpr (by simpa [coeff] using hw₀)
        have hw₀_filt : FreeMonoid.ofList w₀ ∈ (toMA (f d₀ i₀).1).coeff.support.filter
            (fun w => ∃ u : List Alph, w.toList = u.map Sum.inl ++ [Sum.inr b₀] ++ r₀) :=
          Finset.mem_filter.mpr ⟨hw₀_supp, ⟨u₀, by simp [hw₀_eq]⟩⟩
        rw [Finset.sum_eq_single (FreeMonoid.ofList w₀)]
        · rw [FreeMonoid.toList_ofList, hw₀_eq, htake_filt u₀ b₀ r₀, coeff_smul, coeff_evalWord,
            ite_eq_left rfl]
          simp [coeff]
        · intro w hw hne
          rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu_eq⟩
          rw [hu_eq, htake_filt u b₀ r₀, coeff_smul, coeff_evalWord, ite_eq_right]
          · simp
          · intro heq
            apply hne
            exact FreeMonoid.toListEquiv.injective (show w.toList = w₀ by rw [hu_eq, hw₀_eq, heq])
        · intro hnot; exact absurd hw₀_filt hnot
      have h0 : coeff u₀ (s d₀ i₀) = 0 := by rw [hs0 d₀ i₀, coeff_zero]
      exact hw₀ (h0.symm.trans hcoeff_u0).symm
  have hsurj : Function.Surjective toF := by
    intro y
    have hy_eval : y.1 ∈ W.evalHom.range := by
      rw [evalHom_range_eq_subalgebra W]; exact y.2.1
    rcases hy_eval with ⟨x, hx⟩
    let x' := markerPartA (k + 1) x
    have hx' : W.evalHom x' = y.1 := by
      change W.evalHom x = y.1 at hx
      change W.evalHom (markerPartA (k + 1) x) = y.1
      rw [← markerPartB_evalHom, hx, y.2.2.1]
    have hx'_m : markerPartA (k + 1) x' = x' := gradeProj_idem markerDegA (k + 1) x
    have hword_ex : ∀ w : FreeMonoid (Alph ⊕ (RuleIdx × Fin r)),
        w ∈ (toMA x').coeff.support →
        ∃ t : (d : ℕ) → Fin (Module.finrank K (basisComplement W d)) →
          FreeAlgebra K (Alph ⊕ (Z × Fin r)),
          (∀ d ≥ w.toList.length + 2, ∀ i, t d i = 0) ∧
          (∀ d i, t d i ∈ W.subalgebra ∧ markerPartB k (t d i) = t d i) ∧
          W.evalHom (evalWord w.toList) = ∑ d ∈ Finset.range (w.toList.length + 2),
            ∑ i, vVec W d i * t d i := by
      intro w hw
      have hinr_w : inrCount w.toList = k + 1 :=
        forall_of_gradeProj_eq_self hx'_m _
          (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
      have hpos_w : 0 < inrCount w.toList := by omega
      rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos_w) with
        ⟨⟨u, b, rest⟩, hsp⟩
      have hw_eq := (splitFirstInr_eq_some_iff w.toList u b rest).mp hsp.symm
      have hinr_rest : inrCount rest = k := by
        have h := inrCount_eq_of_splitFirstInr hsp.symm
        omega
      let m₁ := u.length + 2
      have hpref_sub : W.evalHom (evalWord (u.map Sum.inl ++ [Sum.inr b])) ∈ bigradedSubmodule W 1 m₁ := by
        have hA1 : markerPartA 1 (evalWord (K := K) (u.map Sum.inl ++ [Sum.inr b])) =
            evalWord (u.map Sum.inl ++ [Sum.inr b]) := by
          apply gradeProj_eq_self_of_forall
          intro v hv
          rw [coeff_evalWord] at hv
          split_ifs at hv with heq
          · subst heq; simp [markerDegA, inrCount_append]
          · exact absurd rfl hv
        have hAhom : homogPart (u.length + 1)
            (evalWord (K := K) (u.map Sum.inl ++ [Sum.inr b])) =
            evalWord (u.map Sum.inl ++ [Sum.inr b]) := by
          apply homogPart_eq_self_of_forall_len
          intro v hv
          rw [coeff_evalWord] at hv
          split_ifs at hv with heq
          · subst heq; simp
          · exact absurd rfl hv
        have hmemA : evalWord (K := K) (u.map Sum.inl ++ [Sum.inr b]) ∈
            oneMarkerHomogSubA K Alph RuleIdx r (u.length + 1) := ⟨hA1, hAhom⟩
        exact (evalEdgeHomogMap W (u.length + 1) ⟨_, hmemA⟩).2
      obtain ⟨s_w, _, hs_w_eq⟩ := graded_rightS_span W m₁ ⟨_, hpref_sub⟩
      dsimp only at hs_w_eq
      have hm₁_le : m₁ ≤ w.toList.length + 1 := by
        have hlen := congrArg List.length hw_eq
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen
        omega
      let t : (d : ℕ) → Fin (Module.finrank K (basisComplement W d)) →
          FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
        fun d i => if h : d < m₁ + 1 then
          embedTapeB (s_w ⟨d, h⟩ i) * W.evalHom (evalWord rest) else 0
      refine ⟨t, fun d hd i => dite_eq_right (by omega), fun d i => ?_, ?_⟩
      · dsimp only [t]
        split_ifs with hd
        · have hsub : embedTapeB (s_w ⟨d, hd⟩ i) * W.evalHom (evalWord rest) ∈ W.subalgebra :=
            Subalgebra.mul_mem _
              (by rw [← evalHom_range_eq_subalgebra W]; exact ⟨embedTapeA _, evalHom_embedTapeA W _⟩)
              (by rw [← evalHom_range_eq_subalgebra W]; exact ⟨evalWord rest, rfl⟩)
          have hm_rest : markerPartA k (evalWord (K := K) rest) = evalWord rest := by
            apply gradeProj_eq_self_of_forall
            intro v hv
            rw [coeff_evalWord] at hv
            split_ifs at hv with heq
            · subst heq; exact hinr_rest
            · exact absurd rfl hv
          have hm_B : markerPartB k (embedTapeB (s_w ⟨d, hd⟩ i) * W.evalHom (evalWord rest)) =
              embedTapeB (s_w ⟨d, hd⟩ i) * W.evalHom (evalWord rest) :=
            markerPartB_mul_of_add (Nat.zero_add k) (markerPartB_embedTapeB _)
              (by rw [markerPartB_evalHom, hm_rest])
          exact ⟨hsub, hm_B⟩
        · exact ⟨Subalgebra.zero_mem _, map_zero _⟩
      · have hw_eq' : w.toList = (u.map Sum.inl ++ [Sum.inr b]) ++ rest := hw_eq
        have hrange_sum :
            (∑ d : Fin (m₁ + 1), ∑ i, vVec W d.1 i * embedTapeB (s_w d i)) * W.evalHom (evalWord rest) =
              ∑ d ∈ Finset.range (m₁ + 1), ∑ i, vVec W d i * t d i := by
          rw [← Fin.sum_univ_eq_sum_range (fun d => ∑ i, vVec W d i * t d i) (m₁ + 1),
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [t]
          rw [dite_eq_left d.2, mul_assoc]
        have hw_len_ge : m₁ + 1 ≤ (u.map Sum.inl ++ [Sum.inr b] ++ rest).length + 2 := by
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, m₁]
          omega
        rw [hw_eq', evalWord_append, map_mul, hs_w_eq, hrange_sum]
        rw [← Finset.sum_subset (Finset.range_mono hw_len_ge)]
        · intro d _ hnot
          apply Finset.sum_eq_zero
          intro i _
          have hd_nlt : ¬ d < m₁ + 1 := fun h => hnot (Finset.mem_range.mpr h)
          dsimp only [t]
          rw [dite_eq_right hd_nlt, mul_zero]
    choose t_w ht_bound ht_mem ht_eq using fun w : { w // w ∈ (toMA x').coeff.support } =>
      hword_ex w.1 w.2
    let N : ℕ := max n ((toMA x').coeff.support.attach.sup (fun w => w.1.toList.length + 1))
    let T : (d : ℕ) → Fin (Module.finrank K (basisComplement W d)) →
        FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
      fun d i => ∑ w ∈ (toMA x').coeff.support.attach,
        (toMA x').coeff w.1 • t_w w d i
    have hT_mem : ∀ d i, T d i ∈ W.subalgebra ∧ markerPartB k (T d i) = T d i := by
      intro d i
      refine ⟨Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _ (ht_mem w d i).1 _, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, (ht_mem w d i).2]
    have hy_sum : y.1 = ∑ d ∈ Finset.range (N + 1), ∑ i, vVec W d i * T d i := by
      rw [← hx', ← sum_coeff_evalWord x', map_sum]
      have heq_att : (∑ w ∈ (toMA x').coeff.support, W.evalHom ((toMA x').coeff w • evalWord w.toList)) =
          ∑ w ∈ (toMA x').coeff.support.attach, (toMA x').coeff w.1 • W.evalHom (evalWord w.1.toList) := by
        rw [← Finset.sum_attach (toMA x').coeff.support
          (fun w => W.evalHom ((toMA x').coeff w • evalWord w.toList))]
        refine Finset.sum_congr rfl fun w _ => map_smul W.evalHom _ _
      rw [heq_att]
      simp_rw [ht_eq]
      have hpad : ∀ w ∈ (toMA x').coeff.support.attach,
          (toMA x').coeff w.1 • (∑ d ∈ Finset.range (w.1.toList.length + 2), ∑ i, vVec W d i * t_w w d i) =
            ∑ d ∈ Finset.range (N + 1), ∑ i, vVec W d i * ((toMA x').coeff w.1 • t_w w d i) := by
        intro w _
        have hw_le : w.1.toList.length + 2 ≤ N + 1 := by
          have hle := Finset.le_sup (f := fun z : { z // z ∈ (toMA x').coeff.support } => z.1.toList.length + 1)
            (Finset.mem_attach _ w)
          omega
        rw [Finset.smul_sum, ← Finset.sum_subset (Finset.range_mono hw_le)]
        · refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_smul_comm]
        · intro d _ hnot
          apply Finset.sum_eq_zero
          intro i _
          have hd_ge : w.1.toList.length + 2 ≤ d := by
            by_contra hlt
            exact hnot (Finset.mem_range.mpr (by omega))
          rw [ht_bound w d hd_ge i, smul_zero, mul_zero]
      have hcongr := Finset.sum_congr rfl hpad
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
    have hhom_mul : ∀ {d : ℕ} {v f : FreeAlgebra K (Alph ⊕ (Z × Fin r))},
        homogPart d v = v →
        homogPart n (v * f) = if d ≤ n then v * homogPart (n - d) f else 0 := by
      intro d v f hv
      split_ifs with hdn
      · conv_lhs => rw [← sum_coeff_evalWord f, Finset.mul_sum, homogPart_sum]
        conv_rhs => rw [← sum_coeff_evalWord f, homogPart_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_smul_comm, homogPart_smul, homogPart_smul, mul_smul_comm, homogPart_evalWord_loc]
        split_ifs with hw
        · have hwg : homogPart w.toList.length (evalWord (K := K) w.toList) = evalWord w.toList := by
            rw [homogPart_evalWord_loc, ite_eq_left rfl]
          congr 1
          exact homogPart_mul_of_add (by omega : d + w.toList.length = n) hv hwg
        · rw [mul_zero, smul_zero]
          suffices h0 : homogPart n (v * evalWord (K := K) w.toList) = 0 by
            rw [h0, smul_zero]
          apply ext_coeff
          intro u
          rw [coeff_homogPart, coeff_zero]
          split_ifs with hu
          · by_contra hnz
            rw [coeff_mul] at hnz
            obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
            have h1 := forall_len_of_homogPart_eq_self hv _ (left_ne_zero_of_mul hj)
            have h2 := right_ne_zero_of_mul hj
            rw [coeff_evalWord] at h2
            split_ifs at h2 with heq
            · have hlen_u := congrArg List.length (List.take_append_drop j u)
              rw [List.length_append, h1, ← heq, hu] at hlen_u
              omega
            · exact h2 rfl
          · rfl
      · apply ext_coeff
        intro u
        rw [coeff_homogPart, coeff_zero]
        split_ifs with hu
        · by_contra hnz
          rw [coeff_mul] at hnz
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          have h1 := forall_len_of_homogPart_eq_self hv _ (left_ne_zero_of_mul hj)
          have hle : (u.take j).length ≤ u.length := by simp
          omega
        · rfl
    have hy_hom : y.1 = ∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * homogPart (n - d.1) (T d.1 i) := by
      have h := congrArg (homogPart n) hy_sum
      rw [y.2.2.2, homogPart_sum] at h
      have hn_le : n + 1 ≤ N + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hn_le)] at h
      · have hfin : (∑ d : Fin (n + 1), ∑ i, vVec W d.1 i * homogPart (n - d.1) (T d.1 i)) =
            ∑ d ∈ Finset.range (n + 1), ∑ i, vVec W d i * homogPart (n - d) (T d i) :=
          Fin.sum_univ_eq_sum_range (fun d => ∑ i, vVec W d i * homogPart (n - d) (T d i)) (n + 1)
        rw [hfin, h]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [homogPart_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hhom_mul (vVec_mem W d i).2.2, ite_eq_left hdn]
      · intro d _ hnot
        rw [homogPart_sum]
        apply Finset.sum_eq_zero
        intro i _
        have hgt : ¬ d ≤ n := fun hle => hnot (Finset.mem_range.mpr (by omega))
        rw [hhom_mul (vVec_mem W d i).2.2, ite_eq_right hgt]
    let f : (d : Fin (n + 1)) → Fin (Module.finrank K (basisComplement W d.1)) →
        bigradedSubmodule W k (n - d.1) := fun d i =>
      ⟨homogPart (n - d.1) (T d.1 i),
       ⟨homogPart_mem_subalgebra W _ (hT_mem d.1 i).1,
        by rw [← homogPart_markerPartB_comm, (hT_mem d.1 i).2],
        homogPart_idem _ _⟩⟩
    refine ⟨f, ?_⟩
    ext1
    exact hy_hom.symm
  exact LinearEquiv.ofBijective toF ⟨hinj, hsurj⟩

noncomputable def HVseries {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    PowerSeries ℚ :=
  PowerSeries.mk (fun d => (Module.finrank K (basisComplement W d) : ℚ))

@[simp]
private lemma coeff_HVseries {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    PowerSeries.coeff d (HVseries W) = (Module.finrank K (basisComplement W d) : ℚ) := by
  simp [HVseries]

private lemma Rseries_succ_eq {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k : ℕ) :
    Rseries W (k + 1) = HVseries W * Rseries W k := by
  ext n
  rw [coeff_Rseries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun d b =>
      PowerSeries.coeff d (HVseries W) * PowerSeries.coeff b (Rseries W k)) n]
  unfold bigradedDim
  rw [← (stepEquiv W k n).finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun d =>
      Module.finrank K (Fin (Module.finrank K (basisComplement W d)) →
        bigradedSubmodule W k (n - d))) (n + 1)]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, coeff_HVseries, coeff_Rseries, bigradedDim]
  push_cast
  rfl

private lemma hilbertSeries_eq_R0_add_HV_mul {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    hilbertSeries W.subalgebra = Rseries W 0 + HVseries W * hilbertSeries W.subalgebra := by
  ext n
  rw [map_add, coeff_Rseries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun d b =>
      PowerSeries.coeff d (HVseries W) * PowerSeries.coeff b (hilbertSeries W.subalgebra)) n]
  have hLHS : PowerSeries.coeff n (hilbertSeries W.subalgebra) =
      (bigradedDim W 0 n : ℚ) + ∑ k ∈ Finset.range n, (bigradedDim W (k + 1) n : ℚ) := by
    simp only [hilbertSeries, PowerSeries.coeff_mk]
    rw [hilbertCoeff_eq_sum_bigradedDim W n, Finset.sum_range_succ']
    push_cast
    ring
  have hRHS : (∑ p ∈ Finset.range (n + 1),
      PowerSeries.coeff p (HVseries W) * PowerSeries.coeff (n - p) (hilbertSeries W.subalgebra)) =
      ∑ k ∈ Finset.range n, (bigradedDim W (k + 1) n : ℚ) := by
    have hstep1 : ∀ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d (HVseries W) * PowerSeries.coeff (n - d) (hilbertSeries W.subalgebra) =
        ∑ k ∈ Finset.range (n + 1),
          (Module.finrank K (basisComplement W d) : ℚ) * (bigradedDim W k (n - d) : ℚ) := by
      intro d _
      simp only [coeff_HVseries, hilbertSeries, PowerSeries.coeff_mk]
      rw [hilbertCoeff_eq_sum_bigradedDim W (n - d)]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : n - d + 1 ≤ n + 1))]
      intro k _ hnot
      have hgt : n - d < k := by
        by_contra hle
        exact hnot (Finset.mem_range.mpr (by omega))
      rw [bigradedDim_eq_zero_of_lt W hgt, Nat.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range (n + 1),
        (∑ d ∈ Finset.range (n + 1),
          (Module.finrank K (basisComplement W d) : ℚ) * (bigradedDim W k (n - d) : ℚ)) =
        (bigradedDim W (k + 1) n : ℚ) := by
      intro k _
      have hr := congrArg (PowerSeries.coeff n) (Rseries_succ_eq W k)
      rw [coeff_Rseries, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun d b =>
          PowerSeries.coeff d (HVseries W) * PowerSeries.coeff b (Rseries W k)) n] at hr
      simp only [coeff_HVseries, coeff_Rseries] at hr
      exact hr.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ,
      bigradedDim_eq_zero_of_lt W (Nat.lt_succ_self n), Nat.cast_zero, add_zero]
  rw [hLHS, hRHS]

theorem weighted_reciprocal_hilbertSeries
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ} (_hr : 0 < r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne) :
    hilbertSeries W.subalgebra *
      (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X
         - ((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2
         + coreCycleSeries W) = 1 := by
  have hH_eq : hilbertSeries W.subalgebra * (1 - HVseries W) = Rseries W 0 := by
    have h := hilbertSeries_eq_R0_add_HV_mul W
    calc
      hilbertSeries W.subalgebra * (1 - HVseries W)
        = hilbertSeries W.subalgebra - HVseries W * hilbertSeries W.subalgebra := by ring
      _ = (Rseries W 0 + HVseries W * hilbertSeries W.subalgebra) -
            HVseries W * hilbertSeries W.subalgebra := by
          conv_lhs => lhs; rw [h]
      _ = Rseries W 0 := by ring
  have hHV_R0 : HVseries W * Rseries W 0 =
      (((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 - coreCycleSeries W) *
        Rseries W 0 * Rseries W 0 := by
    rw [← Rseries_succ_eq W 0, Rseries_one_eq W hout]
  calc
    hilbertSeries W.subalgebra *
        (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X
           - ((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2
           + coreCycleSeries W)
      = hilbertSeries W.subalgebra *
          ((1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) -
            (((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 -
              coreCycleSeries W) * 1 * 1) := by ring
    _ = hilbertSeries W.subalgebra *
          ((1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) -
            (((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 -
              coreCycleSeries W) *
              (Rseries W 0 * (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) *
              (Rseries W 0 * (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X))) := by
        rw [Rseries_zero_mul W]
    _ = hilbertSeries W.subalgebra *
          ((1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) -
            ((((Fintype.card RuleIdx * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 -
              coreCycleSeries W) * Rseries W 0 * Rseries W 0) *
              (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) *
              (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) := by ring
    _ = hilbertSeries W.subalgebra *
          ((1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) -
            (HVseries W * Rseries W 0) *
              (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) *
              (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) := by
        rw [hHV_R0]
    _ = hilbertSeries W.subalgebra *
          ((1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) -
            HVseries W * (Rseries W 0 * (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) *
              (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X)) := by ring
    _ = hilbertSeries W.subalgebra * (1 - HVseries W) *
          (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) := by
        rw [Rseries_zero_mul W]; ring
    _ = Rseries W 0 * (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X) := by
        rw [hH_eq]
    _ = 1 := Rseries_zero_mul W

end ReciprocalHilbertSeries

/-! ### 5. Four-Rule Nonfree Finitely Presented Example & Disjoint Union Combinator -/

section FourRuleExample
open scoped Classical Matrix

def fourRuleSystem (K : Type*) [Field K] (r : ℕ) :
    WeightedRewriteSystem K (Fin 2) (Fin 4) (Fin 4) r where
  lhs
    | 0 => ⟨false, 0, 0⟩
    | 1 => ⟨false, 1, 1⟩
    | 2 => ⟨true, 0, 2⟩
    | 3 => ⟨false, 0, 3⟩
  rhs
    | 0 => ⟨true, 0, 1⟩
    | 1 => ⟨false, 1, 2⟩
    | 2 => ⟨false, 0, 3⟩
    | 3 => ⟨false, 0, 0⟩
  weight _ := 1
  weight_invertible _ := by simp

theorem fourRuleSystem_outdegLeOne (K : Type*) [Field K] (r : ℕ) :
    (fourRuleSystem K r).outdegLeOne := by
  intro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
  fin_cases ρ₁ <;> fin_cases ρ₂ <;>
    simp [fourRuleSystem, WeightedRewriteSystem.source] at h
  all_goals (rcases h with ⟨rfl, rfl⟩; rfl)

private def fourRuleRank : Fin 4 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

private lemma fourRule_oneCell_step_lt (K : Type*) [Field K] (r : ℕ)
    {ρ₁ ρ₂ : Fin 4}
    (h : (fourRuleSystem K r).target ([], ρ₁, []) =
      (fourRuleSystem K r).source ([], ρ₂, [])) :
    fourRuleRank ρ₁ < fourRuleRank ρ₂ := by
  fin_cases ρ₁ <;> fin_cases ρ₂ <;>
    simp [fourRuleSystem, WeightedRewriteSystem.target, WeightedRewriteSystem.source] at h
  all_goals decide

private lemma list_forall_getElem {α : Type*} {P : α → Prop} {l : List α}
    (h : List.Forall P l) (i : ℕ) (hi : i < l.length) : P (l[i]'hi) :=
  List.forall_iff_forall_mem.mp h _ (List.getElem_mem hi)

private lemma list_of_getElem_forall {α : Type*} {P : α → Prop} {l : List α}
    (h : ∀ (i : ℕ) (hi : i < l.length), P (l[i]'hi)) : List.Forall P l :=
  List.forall_iff_forall_mem.mpr fun _ hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact h i hi

private lemma list_cons_head_tail {α : Type*} :
    ∀ {l : List α} (h : l ≠ []), l.head h :: l.tail = l
  | _ :: _, _ => rfl

private lemma isCycle_getElem_local {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) :
    (∀ i (hi : i + 1 < c.length), W.target (c[i]'(by omega)) = W.source (c[i + 1]'hi)) ∧
    W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hc.1) Nat.one_pos)) =
      W.source (c[0]'(List.length_pos_of_ne_nil hc.1)) := by
  rcases hc with ⟨hne, hchain⟩
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hne
  have hlen : (c.zip (c.tail ++ [c.head hne])).length = c.length := by simp [List.length_tail]; omega
  have hget := list_forall_getElem hchain
  refine ⟨fun i hi => ?_, ?_⟩
  · have hz := hget i (by rw [hlen]; omega)
    simp only [List.getElem_zip] at hz
    have ht_tail : i < c.tail.length := by simp [List.length_tail]; omega
    rwa [List.getElem_append_left ht_tail, List.getElem_tail] at hz
  · have hz := hget (c.length - 1) (by rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos)
    simp only [List.getElem_zip] at hz
    have hge : c.tail.length ≤ c.length - 1 := by simp [List.length_tail]
    have hidx : c.length - 1 - c.tail.length = 0 := by simp [List.length_tail]
    rw [List.getElem_append_right hge] at hz
    simpa only [hidx, List.getElem_singleton, List.head_eq_getElem] using hz

private lemma isCycle_of_getElem_local {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hne : c ≠ [])
    (hlink : ∀ i (hi : i + 1 < c.length), W.target (c[i]'(by omega)) = W.source (c[i + 1]'hi))
    (hwrap : W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) =
      W.source (c[0]'(List.length_pos_of_ne_nil hne))) :
    W.IsCycle c := by
  refine ⟨hne, list_of_getElem_forall fun i hi => ?_⟩
  have hlen : (c.zip (c.tail ++ [c.head hne])).length = c.length := by simp [List.length_tail]; omega
  rw [hlen] at hi
  simp only [List.getElem_zip]
  by_cases hlt1 : i + 1 < c.length
  · have ht_tail : i < c.tail.length := by simp [List.length_tail]; omega
    rw [List.getElem_append_left ht_tail, List.getElem_tail]
    exact hlink i hlt1
  · have heq : i = c.length - 1 := by omega
    subst heq
    have hge : c.tail.length ≤ c.length - 1 := by simp [List.length_tail]
    have hidx : c.length - 1 - c.tail.length = 0 := by simp [List.length_tail]
    rw [List.getElem_append_right hge]
    simpa only [hidx, List.getElem_singleton, List.head_eq_getElem] using hwrap

theorem fourRuleSystem_oneCellAcyclic (K : Type*) [Field K] (r : ℕ) :
    (fourRuleSystem K r).OneCellAcyclic := by
  rintro ⟨edges, hne, hchain⟩
  let n := edges.length
  have hpos : 0 < n := List.length_pos_of_ne_nil hne
  have hforall := list_forall_getElem hchain
  have hlen_zip : (edges.zip (edges.tail ++ [edges.head hne])).length = n := by
    simp [n, List.length_tail]; omega
  let f : ℕ → ℕ := fun t => fourRuleRank (edges[t % n]'(Nat.mod_lt t hpos))
  have hstep : ∀ t : ℕ, f t < f (t + 1) := by
    intro t
    have hmod_lt : t % n < n := Nat.mod_lt t hpos
    have hi : t % n < (edges.zip (edges.tail ++ [edges.head hne])).length := by
      rw [hlen_zip]; exact hmod_lt
    have hlink := hforall (t % n) hi
    simp only [List.getElem_zip] at hlink
    have hnext : (edges.tail ++ [edges.head hne])[t % n]'(by
        dsimp only [n] at hmod_lt hpos ⊢; simp [List.length_tail]; omega) =
        edges[(t + 1) % n]'(Nat.mod_lt (t + 1) hpos) := by
      by_cases hlt1 : t % n + 1 < n
      · have hmod : (t + 1) % n = t % n + 1 := by
          rw [Nat.add_mod]
          by_cases hn1 : n = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt1]
        have hlt_tail : t % n < edges.tail.length := by
          dsimp only [n] at hlt1 hpos ⊢; simp [List.length_tail]; omega
        rw [List.getElem_append_left hlt_tail, List.getElem_tail]
        simp [hmod]
      · have heq : t % n = n - 1 := by omega
        have hmod : (t + 1) % n = 0 := by
          have := Nat.add_mod t 1 n
          rw [heq] at this
          by_cases hn1 : n = 1
          · simp [hn1, Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self] at this
            exact this
        have hge_tail : edges.tail.length ≤ t % n := by
          rw [heq]; dsimp only [n]; simp [List.length_tail]
        rw [List.getElem_append_right hge_tail]
        have hidx : t % n - edges.tail.length = 0 := by
          rw [heq]; dsimp only [n]; simp [List.length_tail]
        simp only [hidx, List.getElem_singleton, hmod, List.head_eq_getElem]
    rw [hnext] at hlink
    exact fourRule_oneCell_step_lt K r hlink
  have hmono : ∀ k : ℕ, f 0 < f (k + 1) := by
    intro k
    induction k with
    | zero => exact hstep 0
    | succ k ih => exact lt_trans ih (hstep (k + 1))
  have hcontra : f 0 < f n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    exact hmono m
  have hfn : f n = f 0 := by
    dsimp only [f]
    simp [Nat.mod_self]
  omega

def fourRuleCoreEdges : List (List (Fin 2) × Fin 4 × List (Fin 2)) :=
  [([], 0, [1]), ([0], 1, []), ([], 2, [1]), ([], 3, [1])]

theorem fourRuleCoreEdges_isCoreCycle (K : Type*) [Field K] (r : ℕ) :
    (fourRuleSystem K r).IsCoreCycle fourRuleCoreEdges := by
  refine ⟨⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩,
    ⟨([], 0, [1]), by simp [fourRuleCoreEdges], rfl⟩,
    ⟨([0], 1, []), by simp [fourRuleCoreEdges], rfl⟩⟩
  · simp [fourRuleCoreEdges, fourRuleSystem, WeightedRewriteSystem.target,
      WeightedRewriteSystem.source]
  · simp [fourRuleCoreEdges, fourRuleSystem, WeightedRewriteSystem.source, List.nodup_cons]

private lemma fourRule_step_quad (K : Type*) [Field K] (r : ℕ)
    {e₁ e₂ : List (Fin 2) × Fin 4 × List (Fin 2)}
    (h : (fourRuleSystem K r).target e₁ = (fourRuleSystem K r).source e₂) :
    (e₁.2.1 = 0 → ∃ u v, e₁ = (u, 0, 1 :: v) ∧ e₂ = (u ++ [0], 1, v)) ∧
    (e₁.2.1 = 1 → ∃ u v, e₁ = (u ++ [0], 1, v) ∧ e₂ = (u, 2, 1 :: v)) ∧
    (e₁.2.1 = 2 → ∃ u v, e₁ = (u, 2, v) ∧ e₂ = (u, 3, v)) ∧
    (e₁.2.1 = 3 → ∃ u v, e₁ = (u, 3, v) ∧ e₂ = (u, 0, v)) := by
  rcases e₁ with ⟨u₁, ρ₁, v₁⟩
  rcases e₂ with ⟨u₂, ρ₂, v₂⟩
  fin_cases ρ₁ <;> fin_cases ρ₂ <;>
    simp [fourRuleSystem, WeightedRewriteSystem.target, WeightedRewriteSystem.source] at h
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => ⟨u₁, v₂, rfl, rfl⟩, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h⟩
  · rcases h with ⟨hu, rfl⟩
    exact ⟨fun h => by simp at h, fun _ => ⟨u₂, v₁, Prod.ext hu rfl, rfl⟩,
      fun h => by simp at h, fun h => by simp at h⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨fun h => by simp at h, fun h => by simp at h,
      fun _ => ⟨u₁, v₁, rfl, rfl⟩, fun h => by simp at h⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h, fun _ => ⟨u₁, v₁, rfl, rfl⟩⟩

theorem fourRuleSystem_isCoreCycle_iff_rotate (K : Type*) [Field K] (r : ℕ)
    {c : List (List (Fin 2) × Fin 4 × List (Fin 2))} :
    (fourRuleSystem K r).IsCoreCycle c ↔ ∃ k < 4, fourRuleCoreEdges.rotate k = c := by
  constructor
  · intro hc
    have hcyc := hc.1.1
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hcyc.1
    have hlink := (isCycle_getElem_local hcyc).1
    let g : ℕ → List (Fin 2) × Fin 4 × List (Fin 2) :=
      fun t => c[t % c.length]'(Nat.mod_lt t hpos)
    have hg_step : ∀ t : ℕ, (fourRuleSystem K r).target (g t) = (fourRuleSystem K r).source (g (t + 1)) := by
      intro t
      dsimp only [g]
      by_cases hlt1 : t % c.length + 1 < c.length
      · have hmod : (t + 1) % c.length = t % c.length + 1 := by
          rw [Nat.add_mod]
          by_cases h1 : c.length = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < c.length), Nat.mod_eq_of_lt hlt1]
        have hs := hlink (t % c.length) hlt1
        simpa [hmod] using hs
      · have heq : t % c.length = c.length - 1 := by have := Nat.mod_lt t hpos; omega
        have hmod : (t + 1) % c.length = 0 := by
          have := Nat.add_mod t 1 c.length
          rw [heq] at this
          by_cases h1 : c.length = 1
          · simp [h1, Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < c.length),
              show c.length - 1 + 1 = c.length by omega, Nat.mod_self] at this
            exact this
        have hwrap := (isCycle_getElem_local hcyc).2
        simpa [heq, hmod] using hwrap
    have hex0 : ∃ t₀ : ℕ, (g t₀).2.1 = 0 := by
      match h0 : (g 0).2.1 with
      | 0 => exact ⟨0, h0⟩
      | 1 =>
        have h1 := (fourRule_step_quad K r (hg_step 0)).2.1 h0
        rcases h1 with ⟨u, v, _, hg1⟩
        have h2 := (fourRule_step_quad K r (hg_step 1)).2.2.1 (by simp [hg1])
        rcases h2 with ⟨u', v', _, hg2⟩
        have h3 := (fourRule_step_quad K r (hg_step 2)).2.2.2 (by simp [hg2])
        rcases h3 with ⟨u'', v'', _, hg3⟩
        exact ⟨3, by simp [hg3]⟩
      | 2 =>
        have h2 := (fourRule_step_quad K r (hg_step 0)).2.2.1 h0
        rcases h2 with ⟨u', v', _, hg1⟩
        have h3 := (fourRule_step_quad K r (hg_step 1)).2.2.2 (by simp [hg1])
        rcases h3 with ⟨u'', v'', _, hg2⟩
        exact ⟨2, by simp [hg2]⟩
      | 3 =>
        have h3 := (fourRule_step_quad K r (hg_step 0)).2.2.2 h0
        rcases h3 with ⟨u'', v'', _, hg1⟩
        exact ⟨1, by simp [hg1]⟩
    rcases hex0 with ⟨t₀, ht₀⟩
    obtain ⟨u, v, hg0, _⟩ := (fourRule_step_quad K r (hg_step t₀)).1 ht₀
    have hper : ∀ k : ℕ, g (t₀ + k) =
        if k % 4 = 0 then (u, 0, 1 :: v)
        else if k % 4 = 1 then (u ++ [0], 1, v)
        else if k % 4 = 2 then (u, 2, 1 :: v)
        else (u, 3, 1 :: v) := by
      intro k
      induction k with
      | zero => simp [hg0]
      | succ k ih =>
        have hmod : k % 4 < 4 := Nat.mod_lt k (by decide)
        interval_cases hm : k % 4
        · have ihk : g (t₀ + k) = (u, 0, 1 :: v) := by simpa [hm] using ih
          have hstep := (fourRule_step_quad K r (hg_step (t₀ + k))).1 (by simp [ihk])
          rcases hstep with ⟨u', v', hq, hs⟩
          rw [ihk, Prod.mk.injEq, Prod.mk.injEq, List.cons.injEq] at hq
          rcases hq with ⟨rfl, _, _, rfl⟩
          have hm1 : (k + 1) % 4 = 1 := by omega
          simpa [Nat.add_assoc, hm1] using hs
        · have ihk : g (t₀ + k) = (u ++ [0], 1, v) := by simpa [hm] using ih
          have hstep := (fourRule_step_quad K r (hg_step (t₀ + k))).2.1 (by simp [ihk])
          rcases hstep with ⟨u', v', hq, hs⟩
          rw [ihk, Prod.mk.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨hu', _, hv'⟩
          have hu_eq : u = u' := List.append_cancel_right hu'
          subst hu_eq hv'
          have hm1 : (k + 1) % 4 = 2 := by omega
          simpa [Nat.add_assoc, hm1] using hs
        · have ihk : g (t₀ + k) = (u, 2, 1 :: v) := by simpa [hm] using ih
          have hstep := (fourRule_step_quad K r (hg_step (t₀ + k))).2.2.1 (by simp [ihk])
          rcases hstep with ⟨u', v', hq, hs⟩
          rw [ihk, Prod.mk.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, _, rfl⟩
          have hm1 : (k + 1) % 4 = 3 := by omega
          simpa [Nat.add_assoc, hm1] using hs
        · have ihk : g (t₀ + k) = (u, 3, 1 :: v) := by simpa [hm] using ih
          have hstep := (fourRule_step_quad K r (hg_step (t₀ + k))).2.2.2 (by simp [ihk])
          rcases hstep with ⟨u', v', hq, hs⟩
          rw [ihk, Prod.mk.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, _, rfl⟩
          have hm1 : (k + 1) % 4 = 0 := by omega
          simpa [Nat.add_assoc, hm1] using hs
    have hmem_quad : ∀ e ∈ c, e = (u, 0, 1 :: v) ∨ e = (u ++ [0], 1, v) ∨
        e = (u, 2, 1 :: v) ∨ e = (u, 3, 1 :: v) := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      let k := j + (c.length - t₀ % c.length)
      have htk : (t₀ + k) % c.length = j := by
        have ht_lt := Nat.mod_lt t₀ hpos
        have h1 : t₀ + k = (t₀ / c.length) * c.length + c.length + j := by
          have hdiv := Nat.div_add_mod t₀ c.length
          rw [Nat.mul_comm (t₀ / c.length) c.length]
          omega
        rw [h1, show (t₀ / c.length) * c.length + c.length + j =
            j + (t₀ / c.length + 1) * c.length by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hg_eq : g (t₀ + k) = c[j]'hj := by simp [g, htk]
      rw [← hg_eq, hper k]
      have hm4 : k % 4 < 4 := Nat.mod_lt k (by decide)
      interval_cases hm : k % 4 <;> simp
    have hu_nil : u = [] := by
      rcases hc.2.1 with ⟨e, he, he1⟩
      rcases hmem_quad e he with rfl | rfl | rfl | rfl
      · exact he1
      · simp at he1
      · exact he1
      · exact he1
    have hv_nil : v = [] := by
      rcases hc.2.2 with ⟨e, he, he2⟩
      rcases hmem_quad e he with rfl | rfl | rfl | rfl
      · simp at he2
      · exact he2
      · simp at he2
      · simp at he2
    have he0_mem : ([], 0, [1]) ∈ c := by
      have hm : g t₀ ∈ c := List.getElem_mem _
      simpa [hg0, hu_nil, hv_nil] using hm
    exact simpleCycle_is_rotate_of_mem (fourRuleSystem K r) (fourRuleSystem_outdegLeOne K r)
      (fourRuleCoreEdges_isCoreCycle K r).1 hc.1 (by simp [fourRuleCoreEdges]) he0_mem
  · rintro ⟨k, hk, rfl⟩
    have hcore := fourRuleCoreEdges_isCoreCycle K r
    have hcyc : (fourRuleSystem K r).IsCycle (fourRuleCoreEdges.rotate k) :=
      isCycle_rotate hcore.1.1 k
    have hnodup : ((fourRuleCoreEdges.rotate k).map (fourRuleSystem K r).source).Nodup := by
      rw [List.map_rotate]
      exact List.nodup_rotate.mpr hcore.1.2
    refine ⟨⟨hcyc, hnodup⟩, ?_, ?_⟩
    · rcases hcore.2.1 with ⟨e, he, he1⟩
      exact ⟨e, List.mem_rotate.mpr he, he1⟩
    · rcases hcore.2.2 with ⟨e, he, he2⟩
      exact ⟨e, List.mem_rotate.mpr he, he2⟩

theorem fourRuleSystem_coreCycles (K : Type*) [Field K] (r : ℕ) :
    (∀ c, (fourRuleSystem K r).IsCoreCycle c → ∃ k < 4, fourRuleCoreEdges.rotate k = c) ∧
    (∃! c₀, (fourRuleSystem K r).IsCanonCore c₀) ∧
    (∀ c, (fourRuleSystem K r).IsCoreCycle c →
      (fourRuleSystem K r).cycleProduct (c.map fun e => e.2.1) = 1 ∧ coreTapeLen c = 2) ∧
    coreCycleSeries (fourRuleSystem K r) = (r : PowerSeries ℚ) * PowerSeries.X ^ 3 := by
  have hcyc_all : ∀ c, (fourRuleSystem K r).IsCoreCycle c →
      (fourRuleSystem K r).cycleProduct (c.map fun e => e.2.1) = 1 ∧ coreTapeLen c = 2 := by
    intro c hc
    refine ⟨cycleProduct_eq_one_of_weight_eq_one (fourRuleSystem K r) (fun _ => rfl) _, ?_⟩
    obtain ⟨k, hk, rfl⟩ := (fourRuleSystem_isCoreCycle_iff_rotate K r).mp hc
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [fourRuleCoreEdges, coreTapeLen, edgeTapeLen]
  have hcanon : ∃! c₀, (fourRuleSystem K r).IsCanonCore c₀ := by
    let rankFn : Fin 4 → ℕ := fun k =>
      cfgRank ((fourRuleSystem K r).source (fourRuleCoreEdges[k.1]'(by simp [fourRuleCoreEdges])))
    obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ rankFn Finset.univ_nonempty
    let c₀ := fourRuleCoreEdges.rotate k₀.1
    have hcore₀ : (fourRuleSystem K r).IsCoreCycle c₀ :=
      (fourRuleSystem_isCoreCycle_iff_rotate K r).mpr ⟨k₀.1, k₀.2, rfl⟩
    have hc₀_len : c₀.length = 4 := by simp [c₀, fourRuleCoreEdges]
    have hc₀_ne : c₀ ≠ [] := hcore₀.1.1.1
    have hhead₀ : c₀.head hc₀_ne = fourRuleCoreEdges[k₀.1]'(by simp [fourRuleCoreEdges]) := by
      have h0 : c₀[0]'(by omega) = c₀.head hc₀_ne := (List.head_eq_getElem hc₀_ne).symm
      rw [← h0]
      simp [c₀, List.getElem_rotate, fourRuleCoreEdges, Nat.mod_eq_of_lt k₀.2]
    have hmin₀ : (fourRuleSystem K r).IsMinStart c₀ := by
      refine ⟨hc₀_ne, fun e he => ?_⟩
      have he_mem : e ∈ c₀ := List.mem_of_mem_tail he
      have he_four : e ∈ fourRuleCoreEdges := by
        simpa [c₀, List.mem_rotate] using he_mem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_four
      have hj4 : j < 4 := by simpa [fourRuleCoreEdges] using hj
      have hne_idx : (⟨j, hj4⟩ : Fin 4) ≠ k₀ := by
        intro heq
        have hj_eq : j = k₀.1 := congrArg Fin.val heq
        have hnodup : c₀.Nodup := List.Nodup.of_map (fourRuleSystem K r).source hcore₀.1.2
        have he_tail : c₀.head hc₀_ne ∈ c₀.tail := by
          have hj' : j = k₀.1 := hj_eq
          subst hj'
          rwa [hhead₀]
        have hcons : c₀.head hc₀_ne :: c₀.tail = c₀ := list_cons_head_tail hc₀_ne
        rw [← hcons, List.nodup_cons] at hnodup
        exact hnodup.1 he_tail
      have hle : rankFn k₀ ≤ rankFn ⟨j, hj4⟩ := hk₀_min ⟨j, hj4⟩ (Finset.mem_univ _)
      have hne_rank : rankFn k₀ ≠ rankFn ⟨j, hj4⟩ := by
        intro hreq
        have hsrc := (fourRuleSystem_outdegLeOne K r) (cfgRank_injective hreq)
        have : k₀.1 = j := by
          fin_cases k₀ <;> interval_cases j <;>
            simp [fourRuleCoreEdges] at hsrc <;> contradiction
        exact hne_idx (Fin.ext this.symm)
      rw [hhead₀]
      exact lt_of_le_of_ne hle hne_rank
    refine ⟨c₀, ⟨hcore₀, hmin₀⟩, fun c hc => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (fourRuleSystem_isCoreCycle_iff_rotate K r).mp hc.1
    by_contra hne_c
    have hk_ne : k ≠ k₀.1 := fun h => hne_c (by rw [h])
    rcases hc.2 with ⟨hne', hmin'⟩
    have hhead_mem : fourRuleCoreEdges[k]'(by simp [fourRuleCoreEdges]; exact hk) =
        (fourRuleCoreEdges.rotate k).head hne' := by
      have h0 : (fourRuleCoreEdges.rotate k)[0]'(by simp [fourRuleCoreEdges]) =
          (fourRuleCoreEdges.rotate k).head hne' := (List.head_eq_getElem hne').symm
      rw [← h0]
      simp [List.getElem_rotate, fourRuleCoreEdges, Nat.mod_eq_of_lt hk]
    have hk₀_mem : fourRuleCoreEdges[k₀.1]'(by simp [fourRuleCoreEdges]) ∈
        (fourRuleCoreEdges.rotate k).tail := by
      have hcons : (fourRuleCoreEdges.rotate k).head hne' ::
          (fourRuleCoreEdges.rotate k).tail = fourRuleCoreEdges.rotate k :=
        list_cons_head_tail hne'
      have hin : fourRuleCoreEdges[k₀.1]'(by simp [fourRuleCoreEdges]) ∈
          fourRuleCoreEdges.rotate k := by
        rw [List.mem_rotate]
        exact List.getElem_mem _
      rw [← hcons, List.mem_cons] at hin
      rcases hin with heq | htail
      · rw [← hhead_mem] at heq
        exfalso
        have : k₀.1 = k :=
          (List.Nodup.getElem_inj_iff
            (List.Nodup.of_map (fourRuleSystem K r).source (fourRuleCoreEdges_isCoreCycle K r).1.2)).mp
            heq
        exact hk_ne this.symm
      · exact htail
    have hlt := hmin' _ hk₀_mem
    rw [← hhead_mem] at hlt
    have hle := hk₀_min ⟨k, hk⟩ (Finset.mem_univ _)
    exact absurd hlt (not_lt_of_ge hle)
  refine ⟨fun c hc => (fourRuleSystem_isCoreCycle_iff_rotate K r).mp hc, hcanon, hcyc_all, ?_⟩
  rcases hcanon with ⟨c₀, hc₀, hc₀_uniq⟩
  have hcore_eq : ∀ d : ℕ, coreCycleCoeff (fourRuleSystem K r) d = if d = 3 then r else 0 := by
    intro d
    split_ifs with hd
    · subst hd
      unfold coreCycleCoeff
      have hc₀_mem : c₀ ∈ (finite_canonCoreCycles_of_deg (fourRuleSystem K r) 3).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hc₀, by rw [(hcyc_all c₀ hc₀.1).2]⟩
      rw [Finset.sum_eq_single c₀]
      · have hprod : (fourRuleSystem K r).cycleProduct (c₀.map fun e => e.2.1) = 1 :=
          (hcyc_all c₀ hc₀.1).1
        have hker : coreEigenspace (fourRuleSystem K r) c₀ = ⊤ := by
          unfold coreEigenspace
          rw [hprod, show Matrix.toLin' (1 : Matrix (Fin r) (Fin r) K) = 1 from Matrix.mulVecLin_one,
            sub_self, LinearMap.ker_zero]
        rw [hker, finrank_top, Module.finrank_pi, Fintype.card_fin]
      · intro c hc hne
        rw [Set.Finite.mem_toFinset] at hc
        exact absurd (hc₀_uniq c hc.1) hne
      · intro hnot; exact absurd hc₀_mem hnot
    · unfold coreCycleCoeff
      apply Finset.sum_eq_zero
      intro c hc
      rw [Set.Finite.mem_toFinset] at hc
      exfalso
      have h2 := (hcyc_all c hc.1.1).2
      have hd_eq : coreTapeLen c + 1 = d := hc.2
      omega
  ext d
  rw [coeff_coreCycleSeries, hcore_eq d]
  by_cases hd3 : 3 ≤ d
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd3
    rw [PowerSeries.coeff_mul_X_pow]
    by_cases hd0 : d' = 0
    · subst hd0
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · have hne3 : d' + 3 ≠ 3 := by omega
      rw [ite_eq_right hne3, Nat.cast_zero, ← map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ),
        PowerSeries.coeff_C, ite_eq_right hd0]
  · have hlt3 : d < 3 := by omega
    have hne3 : d ≠ 3 := by omega
    rw [ite_eq_right hne3, Nat.cast_zero, PowerSeries.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hbd : b ≤ d := (Finset.mem_antidiagonal.mp hab) ▸ Nat.le_add_left b a
    have hb3 : b ≠ 3 := by omega
    simp [PowerSeries.coeff_X_pow, hb3]

theorem fourRuleExample_properties (K : Type*) [Field K] :
    ¬ IsFreeAlgSubalgebra.{_, 0, 0} (fourRuleSystem K 1).subalgebra ∧
    IsFinitelyPresentedAlg K (fourRuleSystem K 1).subalgebra ∧
    (∀ G : Finset (FreeAlgebra K (Fin 2 ⊕ (Fin 4 × Fin 1))),
      TwoSidedIdeal.ker (fourRuleSystem K 1).evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) →
      1 ≤ G.card) ∧
    (∃ G : Finset (FreeAlgebra K (Fin 2 ⊕ (Fin 4 × Fin 1))),
      G.card = 1 ∧
      TwoSidedIdeal.ker (fourRuleSystem K 1).evalHom.toRingHom = TwoSidedIdeal.span (G : Set _)) ∧
    hilbertSeries (fourRuleSystem K 1).subalgebra *
      (1 - 2 * PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 := by
  have h1 : ¬ IsFreeAlgSubalgebra.{_, 0, 0} (fourRuleSystem K 1).subalgebra := by
    rw [quadratic_rewrite_criterion (fourRuleSystem K 1) (fun _ => rfl)
      (fourRuleSystem_outdegLeOne K 1) (fourRuleSystem_oneCellAcyclic K 1)]
    intro hno
    exact hno ⟨fourRuleCoreEdges, (fourRuleCoreEdges_isCoreCycle K 1).1.1⟩
  have h2 : IsFinitelyPresentedAlg K (fourRuleSystem K 1).subalgebra := by
    rw [weighted_fp_iff_finite_nonzero_cycles one_pos (fourRuleSystem K 1)
      (fourRuleSystem_outdegLeOne K 1)]
    have hsub : { c : List (List (Fin 2) × Fin 4 × List (Fin 2)) |
        (fourRuleSystem K 1).IsCoreCycle c ∧
        (1 - (fourRuleSystem K 1).cycleProduct (c.map fun e => e.2.1)).det = 0 } ⊆
        (Finset.range 4).image (fun k => fourRuleCoreEdges.rotate k) := by
      intro c hc
      obtain ⟨k, hk, rfl⟩ := (fourRuleSystem_isCoreCycle_iff_rotate K 1).mp hc.1
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    exact ((Finset.range 4).image (fun k => fourRuleCoreEdges.rotate k)).finite_toSet.subset hsub
  have h3 : ∀ G : Finset (FreeAlgebra K (Fin 2 ⊕ (Fin 4 × Fin 1))),
      TwoSidedIdeal.ker (fourRuleSystem K 1).evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) →
      1 ≤ G.card := by
    intro G hG
    have hlb := weighted_cycle_relation_lower_bound one_pos (fourRuleSystem K 1)
      (fourRuleSystem_outdegLeOne K 1) {fourRuleCoreEdges}
      (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact fourRuleCoreEdges_isCoreCycle K 1)
      (Finset.coe_singleton fourRuleCoreEdges ▸ Set.pairwise_singleton _ _) G hG
    have hprod : (fourRuleSystem K 1).cycleProduct (fourRuleCoreEdges.map fun e => e.2.1) = 1 :=
      cycleProduct_eq_one_of_weight_eq_one (fourRuleSystem K 1) (fun _ => rfl) _
    rw [Finset.sum_singleton, hprod,
      show Matrix.toLin' (1 : Matrix (Fin 1) (Fin 1) K) = 1 from Matrix.mulVecLin_one,
      sub_self, LinearMap.ker_zero, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlb
    exact hlb
  have h4 : ∃ G : Finset (FreeAlgebra K (Fin 2 ⊕ (Fin 4 × Fin 1))),
      G.card = 1 ∧
      TwoSidedIdeal.ker (fourRuleSystem K 1).evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) := by
    let v₁ : Fin 1 → K := fun _ => 1
    let g₀ := cycleElement (fourRuleSystem K 1) fourRuleCoreEdges v₁
    refine ⟨{g₀}, Finset.card_singleton g₀, ?_⟩
    rw [ker_eval_eq_span_oneMarker (fourRuleSystem K 1)]
    apply le_antisymm
    · rw [TwoSidedIdeal.span_le]
      intro x hx
      rcases hx with ⟨hx1, hx0⟩
      obtain ⟨L, hL_prop, _, hx_eq⟩ :=
        oneMarker_decomp_cycles (fourRuleSystem K 1) (fourRuleSystem_outdegLeOne K 1) hx1 hx0
      rw [hx_eq]
      have hlist_sum_mem : ∀ ys : List (FreeAlgebra K (Fin 2 ⊕ (Fin 4 × Fin 1))),
          (∀ y ∈ ys, y ∈ TwoSidedIdeal.span (({g₀} : Finset _) : Set _)) →
          ys.sum ∈ TwoSidedIdeal.span (({g₀} : Finset _) : Set _) := by
        intro ys hys
        induction ys with
        | nil => exact TwoSidedIdeal.zero_mem _
        | cons y ys ih =>
          rw [List.sum_cons]
          exact TwoSidedIdeal.add_mem _ (hys y List.mem_cons_self)
            (ih fun z hz => hys z (List.mem_cons_of_mem y hz))
      refine hlist_sum_mem _ fun y hy => ?_
      obtain ⟨⟨c, v⟩, hpL, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hc_simp, _, hv_ker⟩ := hL_prop ⟨c, v⟩ hpL
      obtain ⟨p, s, c₀, hc₀_core, rfl⟩ :=
        exists_coreCycle_of_isSimpleCycle (fourRuleSystem K 1) hc_simp
      obtain ⟨k, hk, hc₀_rot⟩ := (fourRuleSystem_isCoreCycle_iff_rotate K 1).mp hc₀_core
      subst hc₀_rot
      have hc_rot : (fourRuleSystem K 1).IsCoreCycle (fourRuleCoreEdges.rotate k) :=
        (fourRuleSystem_isCoreCycle_iff_rotate K 1).mpr ⟨k, hk, rfl⟩
      have hprod_core : (fourRuleSystem K 1).cycleProduct
          (fourRuleCoreEdges.map fun e => e.2.1) = 1 :=
        cycleProduct_eq_one_of_weight_eq_one (fourRuleSystem K 1) (fun _ => rfl) _
      have hv_eig : v ∈ coreEigenspace (fourRuleSystem K 1) fourRuleCoreEdges := by
        simp [coreEigenspace, hprod_core]
      have hv_ker' : v ∈ coreEigenspace (fourRuleSystem K 1) (fourRuleCoreEdges.rotate k) := by
        rw [mem_coreEigenspace_iff, ← cycleRules_map_wrapEdge p s (fourRuleCoreEdges.rotate k)]
        exact hv_ker
      have hv_eq : v = (v 0) • v₁ := by ext j; fin_cases j; simp [v₁]
      have hce_smul_base : cycleElement (fourRuleSystem K 1) fourRuleCoreEdges v = (v 0) • g₀ := by
        rw [hv_eq, cycleElement_smul_core (fourRuleSystem K 1) (fourRuleCoreEdges_isCoreCycle K 1).1
          (v 0) (by simp [coreEigenspace, hprod_core])]
        simp [g₀, v₁]
      have hce_rot : cycleElement (fourRuleSystem K 1) (fourRuleCoreEdges.rotate k) v =
          (v 0) • g₀ := by
        rw [← hce_smul_base]
        rw [cycleElement_eq_sum_getElem (fourRuleSystem K 1) hc_rot.1 hv_ker',
          cycleElement_eq_sum_getElem (fourRuleSystem K 1) (fourRuleCoreEdges_isCoreCycle K 1).1 hv_eig]
        have hcp : ∀ l : List (Fin 4), (fourRuleSystem K 1).cycleProduct l = 1 := fun l =>
          cycleProduct_eq_one_of_weight_eq_one (fourRuleSystem K 1) (fun _ => rfl) l
        simp only [hcp, Matrix.one_mulVec]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · rw [List.rotate_zero]
        · have hLHS : (∑ t : Fin (fourRuleCoreEdges.rotate 1).length,
              edgeToA₁ ((fourRuleCoreEdges.rotate 1)[t.1]'t.2) v) =
              edgeToA₁ ([0], 1, []) v + edgeToA₁ ([], 2, [1]) v +
                edgeToA₁ ([], 3, [1]) v + edgeToA₁ ([], 0, [1]) v := by
            erw [Fin.sum_univ_four]; rfl
          have hRHS : (∑ t : Fin fourRuleCoreEdges.length,
              edgeToA₁ (fourRuleCoreEdges[t.1]'t.2) v) =
              edgeToA₁ ([], 0, [1]) v + edgeToA₁ ([0], 1, []) v +
                edgeToA₁ ([], 2, [1]) v + edgeToA₁ ([], 3, [1]) v := by
            erw [Fin.sum_univ_four]; rfl
          rw [hLHS, hRHS]
          abel
        · have hLHS : (∑ t : Fin (fourRuleCoreEdges.rotate 2).length,
              edgeToA₁ ((fourRuleCoreEdges.rotate 2)[t.1]'t.2) v) =
              edgeToA₁ ([], 2, [1]) v + edgeToA₁ ([], 3, [1]) v +
                edgeToA₁ ([], 0, [1]) v + edgeToA₁ ([0], 1, []) v := by
            erw [Fin.sum_univ_four]; rfl
          have hRHS : (∑ t : Fin fourRuleCoreEdges.length,
              edgeToA₁ (fourRuleCoreEdges[t.1]'t.2) v) =
              edgeToA₁ ([], 0, [1]) v + edgeToA₁ ([0], 1, []) v +
                edgeToA₁ ([], 2, [1]) v + edgeToA₁ ([], 3, [1]) v := by
            erw [Fin.sum_univ_four]; rfl
          rw [hLHS, hRHS]
          abel
        · have hLHS : (∑ t : Fin (fourRuleCoreEdges.rotate 3).length,
              edgeToA₁ ((fourRuleCoreEdges.rotate 3)[t.1]'t.2) v) =
              edgeToA₁ ([], 3, [1]) v + edgeToA₁ ([], 0, [1]) v +
                edgeToA₁ ([0], 1, []) v + edgeToA₁ ([], 2, [1]) v := by
            erw [Fin.sum_univ_four]; rfl
          have hRHS : (∑ t : Fin fourRuleCoreEdges.length,
              edgeToA₁ (fourRuleCoreEdges[t.1]'t.2) v) =
              edgeToA₁ ([], 0, [1]) v + edgeToA₁ ([0], 1, []) v +
                edgeToA₁ ([], 2, [1]) v + edgeToA₁ ([], 3, [1]) v := by
            erw [Fin.sum_univ_four]; rfl
          rw [hLHS, hRHS]
          abel
      have hwrap : cycleElement (fourRuleSystem K 1)
          ((fourRuleCoreEdges.rotate k).map (wrapEdge p s)) v =
          embedTapeA (evalWord p) * ((v 0) • g₀) * embedTapeA (evalWord s) := by
        rw [← hce_rot]
        exact cycleElement_map_wrapEdge (fourRuleSystem K 1) p s hc_rot.1 hv_ker'
      rw [hwrap, mul_smul_comm, smul_mul_assoc, Algebra.smul_def]
      refine TwoSidedIdeal.mul_mem_left _ _ _ ?_
      refine TwoSidedIdeal.mul_mem_right _ _ _ ?_
      refine TwoSidedIdeal.mul_mem_left _ _ _ ?_
      exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self g₀))
    · rw [TwoSidedIdeal.span_le, Finset.coe_singleton, Set.singleton_subset_iff]
      have hv₁_ker : (1 - (fourRuleSystem K 1).cycleProduct (fourRuleCoreEdges.map fun e => e.2.1)) *ᵥ v₁ = 0 := by
        rw [cycleProduct_eq_one_of_weight_eq_one (fourRuleSystem K 1) (fun _ => rfl), sub_self,
          Matrix.zero_mulVec]
      exact TwoSidedIdeal.subset_span
        ⟨markerPartA_cycleElement (fourRuleSystem K 1) fourRuleCoreEdges v₁,
         evalHom_cycleElement_eq_zero (fourRuleSystem K 1)
          (fourRuleCoreEdges_isCoreCycle K 1).1 hv₁_ker⟩
  have h5 : hilbertSeries (fourRuleSystem K 1).subalgebra *
      (1 - 2 * PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 := by
    have hrec := weighted_reciprocal_hilbertSeries one_pos (fourRuleSystem K 1)
      (fourRuleSystem_outdegLeOne K 1)
    have hc := (fourRuleSystem_coreCycles K 1).2.2.2
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one, hc] at hrec
    norm_num at hrec
    exact hrec
  exact ⟨h1, h2, h3, h4, h5⟩

end FourRuleExample

/-! ### 5.2 Disjoint Union Combinator -/

section DisjointUnion
open scoped Classical Matrix

def WeightedRewriteSystem.disjointUnion
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r) :
    WeightedRewriteSystem K (Alph₁ ⊕ Alph₂) (Z₁ ⊕ Z₂) (RuleIdx₁ ⊕ RuleIdx₂) r where
  lhs
    | Sum.inl ρ => ⟨(W₁.lhs ρ).markerRight, Sum.inl (W₁.lhs ρ).tape, Sum.inl (W₁.lhs ρ).marker⟩
    | Sum.inr ρ => ⟨(W₂.lhs ρ).markerRight, Sum.inr (W₂.lhs ρ).tape, Sum.inr (W₂.lhs ρ).marker⟩
  rhs
    | Sum.inl ρ => ⟨(W₁.rhs ρ).markerRight, Sum.inl (W₁.rhs ρ).tape, Sum.inl (W₁.rhs ρ).marker⟩
    | Sum.inr ρ => ⟨(W₂.rhs ρ).markerRight, Sum.inr (W₂.rhs ρ).tape, Sum.inr (W₂.rhs ρ).marker⟩
  weight
    | Sum.inl ρ => W₁.weight ρ
    | Sum.inr ρ => W₂.weight ρ
  weight_invertible
    | Sum.inl ρ => W₁.weight_invertible ρ
    | Sum.inr ρ => W₂.weight_invertible ρ

def inlEdge {Alph₁ RuleIdx₁ Alph₂ RuleIdx₂ : Type*}
    (e : List Alph₁ × RuleIdx₁ × List Alph₁) :
    List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂) :=
  (e.1.map Sum.inl, Sum.inl e.2.1, e.2.2.map Sum.inl)

def inrEdge {Alph₁ RuleIdx₁ Alph₂ RuleIdx₂ : Type*}
    (e : List Alph₂ × RuleIdx₂ × List Alph₂) :
    List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂) :=
  (e.1.map Sum.inr, Sum.inr e.2.1, e.2.2.map Sum.inr)

lemma inlEdge_injective {Alph₁ RuleIdx₁ Alph₂ RuleIdx₂ : Type*} :
    Function.Injective (inlEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁) (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) := by
  intro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
  simp only [inlEdge, Prod.mk.injEq, Sum.inl.injEq] at h
  rcases h with ⟨hu, rfl, hv⟩
  rw [List.map_injective_iff.mpr Sum.inl_injective hu,
    List.map_injective_iff.mpr Sum.inl_injective hv]

lemma inrEdge_injective {Alph₁ RuleIdx₁ Alph₂ RuleIdx₂ : Type*} :
    Function.Injective (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁) (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) := by
  intro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
  simp only [inrEdge, Prod.mk.injEq, Sum.inr.injEq] at h
  rcases h with ⟨hu, rfl, hv⟩
  rw [List.map_injective_iff.mpr Sum.inr_injective hu,
    List.map_injective_iff.mpr Sum.inr_injective hv]

private lemma disjointUnion_source_inl {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    {r : ℕ} (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (e : List Alph₁ × RuleIdx₁ × List Alph₁) :
    (W₁.disjointUnion W₂).source (inlEdge e) =
      ⟨(W₁.source e).left.map Sum.inl, Sum.inl (W₁.source e).marker, (W₁.source e).right.map Sum.inl⟩ := by
  simp only [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion, inlEdge]
  by_cases hmr : (W₁.lhs e.2.1).markerRight = true <;> simp [hmr]

private lemma disjointUnion_target_inl {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    {r : ℕ} (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (e : List Alph₁ × RuleIdx₁ × List Alph₁) :
    (W₁.disjointUnion W₂).target (inlEdge e) =
      ⟨(W₁.target e).left.map Sum.inl, Sum.inl (W₁.target e).marker, (W₁.target e).right.map Sum.inl⟩ := by
  simp only [WeightedRewriteSystem.target, WeightedRewriteSystem.disjointUnion, inlEdge]
  by_cases hmr : (W₁.rhs e.2.1).markerRight = true <;> simp [hmr]

private lemma disjointUnion_source_inr {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    {r : ℕ} (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (e : List Alph₂ × RuleIdx₂ × List Alph₂) :
    (W₁.disjointUnion W₂).source (inrEdge e) =
      ⟨(W₂.source e).left.map Sum.inr, Sum.inr (W₂.source e).marker, (W₂.source e).right.map Sum.inr⟩ := by
  simp only [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion, inrEdge]
  by_cases hmr : (W₂.lhs e.2.1).markerRight = true <;> simp [hmr]

private lemma disjointUnion_target_inr {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    {r : ℕ} (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (e : List Alph₂ × RuleIdx₂ × List Alph₂) :
    (W₁.disjointUnion W₂).target (inrEdge e) =
      ⟨(W₂.target e).left.map Sum.inr, Sum.inr (W₂.target e).marker, (W₂.target e).right.map Sum.inr⟩ := by
  simp only [WeightedRewriteSystem.target, WeightedRewriteSystem.disjointUnion, inrEdge]
  by_cases hmr : (W₂.rhs e.2.1).markerRight = true <;> simp [hmr]

theorem disjointUnion_outdegLeOne
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (hout₁ : W₁.outdegLeOne) (hout₂ : W₂.outdegLeOne) :
    (W₁.disjointUnion W₂).outdegLeOne := by
  intro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
  rcases ρ₁ with ρ₁ | ρ₁ <;> rcases ρ₂ with ρ₂ | ρ₂
  · let p : Alph₁ ⊕ Alph₂ → Alph₁ := Sum.elim id (fun _ => (W₁.lhs ρ₁).tape)
    have hmap : W₁.source (u₁.map p, ρ₁, v₁.map p) = W₁.source (u₂.map p, ρ₂, v₂.map p) := by
      have hsrc := h
      cases hmr₁ : (W₁.lhs ρ₁).markerRight <;> cases hmr₂ : (W₁.lhs ρ₂).markerRight <;>
        simp only [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion,
          hmr₁, hmr₂, Bool.false_eq_true, ↓reduceIte, OneMarkerCfg.mk.injEq] at hsrc ⊢
      · rcases hsrc with ⟨hl, hz, hr⟩
        exact ⟨congrArg (List.map p) hl, Sum.inl.inj hz, by simpa [p] using congrArg (List.map p) hr⟩
      · rcases hsrc with ⟨hl, hz, hr⟩
        refine ⟨by simpa [List.map_append, p] using congrArg (List.map p) hl, Sum.inl.inj hz,
          by simpa [p] using congrArg (List.map p) hr⟩
      · rcases hsrc with ⟨hl, hz, hr⟩
        refine ⟨by simpa [List.map_append, p] using congrArg (List.map p) hl, Sum.inl.inj hz,
          by simpa [p] using congrArg (List.map p) hr⟩
      · rcases hsrc with ⟨hl, hz, hr⟩
        exact ⟨by simpa [List.map_append, p] using congrArg (List.map p) hl, Sum.inl.inj hz,
          congrArg (List.map p) hr⟩
    have hρ : ρ₁ = ρ₂ := by
      have heq := hout₁ hmap
      exact (congrArg (fun e => e.2.1) heq : ρ₁ = ρ₂)
    subst hρ
    cases hmr : (W₁.lhs ρ₁).markerRight <;>
      simp only [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion, hmr,
        Bool.false_eq_true, ↓reduceIte, OneMarkerCfg.mk.injEq, List.cons.injEq] at h
    · rw [h.1, h.2.2.2]
    · have hu : u₁ = u₂ := List.append_cancel_right h.1
      rw [hu, h.2.2]
  · exfalso
    cases hmr₁ : (W₁.lhs ρ₁).markerRight <;> cases hmr₂ : (W₂.lhs ρ₂).markerRight <;>
      simp [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion, hmr₁, hmr₂] at h
  · exfalso
    cases hmr₁ : (W₂.lhs ρ₁).markerRight <;> cases hmr₂ : (W₁.lhs ρ₂).markerRight <;>
      simp [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion, hmr₁, hmr₂] at h
  · let p : Alph₁ ⊕ Alph₂ → Alph₂ := Sum.elim (fun _ => (W₂.lhs ρ₁).tape) id
    have hmap : W₂.source (u₁.map p, ρ₁, v₁.map p) = W₂.source (u₂.map p, ρ₂, v₂.map p) := by
      have hsrc := h
      cases hmr₁ : (W₂.lhs ρ₁).markerRight <;> cases hmr₂ : (W₂.lhs ρ₂).markerRight <;>
        simp only [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion,
          hmr₁, hmr₂, Bool.false_eq_true, ↓reduceIte, OneMarkerCfg.mk.injEq] at hsrc ⊢
      · rcases hsrc with ⟨hl, hz, hr⟩
        exact ⟨congrArg (List.map p) hl, Sum.inr.inj hz, by simpa [p] using congrArg (List.map p) hr⟩
      · rcases hsrc with ⟨hl, hz, hr⟩
        refine ⟨by simpa [List.map_append, p] using congrArg (List.map p) hl, Sum.inr.inj hz,
          by simpa [p] using congrArg (List.map p) hr⟩
      · rcases hsrc with ⟨hl, hz, hr⟩
        refine ⟨by simpa [List.map_append, p] using congrArg (List.map p) hl, Sum.inr.inj hz,
          by simpa [p] using congrArg (List.map p) hr⟩
      · rcases hsrc with ⟨hl, hz, hr⟩
        exact ⟨by simpa [List.map_append, p] using congrArg (List.map p) hl, Sum.inr.inj hz,
          congrArg (List.map p) hr⟩
    have hρ : ρ₁ = ρ₂ := by
      have heq := hout₂ hmap
      exact (congrArg (fun e => e.2.1) heq : ρ₁ = ρ₂)
    subst hρ
    cases hmr : (W₂.lhs ρ₁).markerRight <;>
      simp only [WeightedRewriteSystem.source, WeightedRewriteSystem.disjointUnion, hmr,
        Bool.false_eq_true, ↓reduceIte, OneMarkerCfg.mk.injEq, List.cons.injEq] at h
    · rw [h.1, h.2.2.2]
    · have hu : u₁ = u₂ := List.append_cancel_right h.1
      rw [hu, h.2.2]

private lemma exists_map_inl_of_forall {α β : Type*} :
    ∀ l : List (α ⊕ β), (∀ x ∈ l, ∃ a, x = Sum.inl a) → ∃ l₁ : List α, l = l₁.map Sum.inl
  | [], _ => ⟨[], rfl⟩
  | Sum.inl a :: xs, h => by
    obtain ⟨l₁, hl₁⟩ := exists_map_inl_of_forall xs (fun x hx => h x (by simp [hx]))
    exact ⟨a :: l₁, by simp [hl₁]⟩
  | Sum.inr b :: _, h => by
    obtain ⟨a, ha⟩ := h (Sum.inr b) (by simp)
    cases ha

private lemma exists_map_inr_of_forall {α β : Type*} :
    ∀ l : List (α ⊕ β), (∀ x ∈ l, ∃ b, x = Sum.inr b) → ∃ l₂ : List β, l = l₂.map Sum.inr
  | [], _ => ⟨[], rfl⟩
  | Sum.inr b :: xs, h => by
    obtain ⟨l₂, hl₂⟩ := exists_map_inr_of_forall xs (fun x hx => h x (by simp [hx]))
    exact ⟨b :: l₂, by simp [hl₂]⟩
  | Sum.inl a :: _, h => by
    obtain ⟨b, hb⟩ := h (Sum.inl a) (by simp)
    cases hb

private lemma oneMarkerCfg_ext {Alph Z : Type*} {a b : OneMarkerCfg Alph Z}
    (h1 : a.left = b.left) (h2 : a.marker = b.marker) (h3 : a.right = b.right) : a = b := by
  cases a; cases b; simp at h1 h2 h3; subst h1 h2 h3; rfl

private lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) :
    l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

theorem disjointUnion_oneCellAcyclic
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (h1cell₁ : W₁.OneCellAcyclic) (h1cell₂ : W₂.OneCellAcyclic) :
    (W₁.disjointUnion W₂).OneCellAcyclic := by
  rintro ⟨edges, hne, hchain⟩
  have hstep_same : ∀ ρ₁ ρ₂ : RuleIdx₁ ⊕ RuleIdx₂,
      (W₁.disjointUnion W₂).target ([], ρ₁, []) = (W₁.disjointUnion W₂).source ([], ρ₂, []) →
      (∃ a₁ a₂, ρ₁ = Sum.inl a₁ ∧ ρ₂ = Sum.inl a₂) ∨
      (∃ b₁ b₂, ρ₁ = Sum.inr b₁ ∧ ρ₂ = Sum.inr b₂) := by
    intro ρ₁ ρ₂ h
    rcases ρ₁ with a₁ | b₁ <;> rcases ρ₂ with a₂ | b₂
    · exact Or.inl ⟨a₁, a₂, rfl, rfl⟩
    · exfalso
      by_cases hmr₁ : (W₁.rhs a₁).markerRight = true <;>
        by_cases hmr₂ : (W₂.lhs b₂).markerRight = true <;>
        simp [WeightedRewriteSystem.target, WeightedRewriteSystem.source,
          WeightedRewriteSystem.disjointUnion, hmr₁, hmr₂] at h
    · exfalso
      by_cases hmr₁ : (W₂.rhs b₁).markerRight = true <;>
        by_cases hmr₂ : (W₁.lhs a₂).markerRight = true <;>
        simp [WeightedRewriteSystem.target, WeightedRewriteSystem.source,
          WeightedRewriteSystem.disjointUnion, hmr₁, hmr₂] at h
    · exact Or.inr ⟨b₁, b₂, rfl, rfl⟩
  have hforall := list_forall_getElem hchain
  have hlen_zip : (edges.zip (edges.tail ++ [edges.head hne])).length = edges.length := by
    simp [List.length_tail]; omega
  have h0_split : (∃ a, edges[0]'(List.length_pos_of_ne_nil hne) = Sum.inl a) ∨
      (∃ b, edges[0]'(List.length_pos_of_ne_nil hne) = Sum.inr b) := by
    cases edges[0]'(List.length_pos_of_ne_nil hne) with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩
  rcases h0_split with ⟨a₀, ha₀⟩ | ⟨b₀, hb₀⟩
  · have hall : ∀ t (ht : t < edges.length), ∃ a, edges[t]'ht = Sum.inl a := by
      intro t
      induction t with
      | zero => intro ht; exact ⟨a₀, ha₀⟩
      | succ t ih =>
        intro ht
        obtain ⟨a, ha⟩ := ih (by omega)
        have hlt_zip : t < (edges.zip (edges.tail ++ [edges.head hne])).length := by
          rw [hlen_zip]; omega
        have hlink := hforall t hlt_zip
        simp only [List.getElem_zip] at hlink
        have hnext : (edges.tail ++ [edges.head hne])[t]'(by simp [List.length_tail]; omega) =
            edges[t + 1]'ht := by
          have ht_tail : t < edges.tail.length := by simp [List.length_tail]; omega
          rw [List.getElem_append_left ht_tail, List.getElem_tail]
        rw [ha, hnext] at hlink
        rcases hstep_same _ _ hlink with ⟨_, a', _, ha'⟩ | ⟨b₁, _, hbad, _⟩
        · exact ⟨a', ha'⟩
        · cases hbad
    obtain ⟨e₁, he₁⟩ := exists_map_inl_of_forall edges (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      exact hall t ht)
    subst he₁
    have hne₁ : e₁ ≠ [] := by intro h0; apply hne; simp [h0]
    apply h1cell₁
    refine ⟨e₁, hne₁, list_of_getElem_forall fun i hi => ?_⟩
    have hi' : i < e₁.length := by simp [List.length_tail] at hi; omega
    have hzi : i < ((e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).zip
        ((e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).tail ++
          [(e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).head hne])).length := by
      simp [List.length_tail]; omega
    have hstep := hforall i hzi
    simp only [List.getElem_zip] at hstep
    have hlhs : (e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂))[i]'(by simpa using hi') =
        Sum.inl (e₁[i]'hi') :=
      List.getElem_map _
    have hi_tail : i < (e₁.tail ++ [e₁.head hne₁]).length := by
      simp [List.length_tail]; omega
    have hlist : ((e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).tail ++
        [(e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).head hne]) =
        (e₁.tail ++ [e₁.head hne₁]).map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂) := by
      simp [List.map_tail, List.head_map, List.map_append]
    have hrhs : ((e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).tail ++
        [(e₁.map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂)).head hne])[i]'(by
          simp [List.length_tail]; omega) =
        Sum.inl ((e₁.tail ++ [e₁.head hne₁])[i]'hi_tail) :=
      (getElem_congr_list hlist _ (by simpa using hi_tail)).trans (List.getElem_map _)
    rw [hlhs, hrhs] at hstep
    have h1 := disjointUnion_target_inl W₁ W₂ ([], e₁[i]'hi', [])
    have h2 := disjointUnion_source_inl W₁ W₂ ([], (e₁.tail ++ [e₁.head hne₁])[i]'hi_tail, [])
    simp only [inlEdge, List.map_nil] at h1 h2
    rw [h1, h2, OneMarkerCfg.mk.injEq] at hstep
    simp only [List.getElem_zip]
    exact oneMarkerCfg_ext
      (List.map_injective_iff.mpr Sum.inl_injective hstep.1)
      (Sum.inl.inj hstep.2.1)
      (List.map_injective_iff.mpr Sum.inl_injective hstep.2.2)
  · have hall : ∀ t (ht : t < edges.length), ∃ b, edges[t]'ht = Sum.inr b := by
      intro t
      induction t with
      | zero => intro ht; exact ⟨b₀, hb₀⟩
      | succ t ih =>
        intro ht
        obtain ⟨b, hb⟩ := ih (by omega)
        have hlt_zip : t < (edges.zip (edges.tail ++ [edges.head hne])).length := by
          rw [hlen_zip]; omega
        have hlink := hforall t hlt_zip
        simp only [List.getElem_zip] at hlink
        have hnext : (edges.tail ++ [edges.head hne])[t]'(by simp [List.length_tail]; omega) =
            edges[t + 1]'ht := by
          have ht_tail : t < edges.tail.length := by simp [List.length_tail]; omega
          rw [List.getElem_append_left ht_tail, List.getElem_tail]
        rw [hb, hnext] at hlink
        rcases hstep_same _ _ hlink with ⟨a₁, _, hbad, _⟩ | ⟨_, b', _, hb'⟩
        · cases hbad
        · exact ⟨b', hb'⟩
    obtain ⟨e₂, he₂⟩ := exists_map_inr_of_forall edges (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      exact hall t ht)
    subst he₂
    have hne₂ : e₂ ≠ [] := by intro h0; apply hne; simp [h0]
    apply h1cell₂
    refine ⟨e₂, hne₂, list_of_getElem_forall fun i hi => ?_⟩
    have hi' : i < e₂.length := by simp [List.length_tail] at hi; omega
    have hzi : i < ((e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).zip
        ((e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).tail ++
          [(e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).head hne])).length := by
      simp [List.length_tail]; omega
    have hstep := hforall i hzi
    simp only [List.getElem_zip] at hstep
    have hlhs : (e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂))[i]'(by simpa using hi') =
        Sum.inr (e₂[i]'hi') :=
      List.getElem_map _
    have hi_tail : i < (e₂.tail ++ [e₂.head hne₂]).length := by
      simp [List.length_tail]; omega
    have hlist : ((e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).tail ++
        [(e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).head hne]) =
        (e₂.tail ++ [e₂.head hne₂]).map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂) := by
      simp [List.map_tail, List.head_map, List.map_append]
    have hrhs : ((e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).tail ++
        [(e₂.map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂)).head hne])[i]'(by
          simp [List.length_tail]; omega) =
        Sum.inr ((e₂.tail ++ [e₂.head hne₂])[i]'hi_tail) :=
      (getElem_congr_list hlist _ (by simpa using hi_tail)).trans (List.getElem_map _)
    rw [hlhs, hrhs] at hstep
    have h1 := disjointUnion_target_inr W₁ W₂ ([], e₂[i]'hi', [])
    have h2 := disjointUnion_source_inr W₁ W₂ ([], (e₂.tail ++ [e₂.head hne₂])[i]'hi_tail, [])
    simp only [inrEdge, List.map_nil] at h1 h2
    rw [h1, h2, OneMarkerCfg.mk.injEq] at hstep
    simp only [List.getElem_zip]
    exact oneMarkerCfg_ext
      (List.map_injective_iff.mpr Sum.inr_injective hstep.1)
      (Sum.inr.inj hstep.2.1)
      (List.map_injective_iff.mpr Sum.inr_injective hstep.2.2)

lemma disjointUnion_isSimpleCycle_of_left
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    {c₁ : List (List Alph₁ × RuleIdx₁ × List Alph₁)}
    (hc₁ : W₁.IsSimpleCycle c₁) :
    (W₁.disjointUnion W₂).IsSimpleCycle (c₁.map inlEdge) := by
  have hne : c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) ≠ [] := by simp [hc₁.1.1]
  have hcyc : (W₁.disjointUnion W₂).IsCycle (c₁.map inlEdge) := by
    refine isCycle_of_getElem_local hne ?_ ?_
    · intro t ht
      have ht' : t + 1 < c₁.length := by simpa using ht
      rw [List.getElem_map, List.getElem_map, disjointUnion_target_inl, disjointUnion_source_inl,
        (isCycle_getElem_local hc₁.1).1 t ht']
    · have hsub : (c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))).length - 1 = c₁.length - 1 := by simp
      simp only [hsub, List.getElem_map]
      rw [disjointUnion_target_inl, disjointUnion_source_inl, (isCycle_getElem_local hc₁.1).2]
  have hnodup : ((c₁.map inlEdge).map (W₁.disjointUnion W₂).source).Nodup := by
    rw [List.map_map]
    have hfn : ((W₁.disjointUnion W₂).source ∘ (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))) =
        (fun cfg : OneMarkerCfg Alph₁ Z₁ =>
          (⟨cfg.left.map Sum.inl, Sum.inl cfg.marker, cfg.right.map Sum.inl⟩ :
            OneMarkerCfg (Alph₁ ⊕ Alph₂) (Z₁ ⊕ Z₂))) ∘ W₁.source := by
      ext e
      exact disjointUnion_source_inl W₁ W₂ e
    rw [hfn, ← List.map_map]
    refine hc₁.2.map ?_
    rintro ⟨l₁, z₁, r₁⟩ ⟨l₂, z₂, r₂⟩ h
    simp only [OneMarkerCfg.mk.injEq, Sum.inl.injEq] at h
    rcases h with ⟨hl, rfl, hr⟩
    rw [List.map_injective_iff.mpr Sum.inl_injective hl,
      List.map_injective_iff.mpr Sum.inl_injective hr]
  exact ⟨hcyc, hnodup⟩

lemma disjointUnion_isSimpleCycle_of_right
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    {c₂ : List (List Alph₂ × RuleIdx₂ × List Alph₂)}
    (hc₂ : W₂.IsSimpleCycle c₂) :
    (W₁.disjointUnion W₂).IsSimpleCycle (c₂.map inrEdge) := by
  have hne : c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) ≠ [] := by simp [hc₂.1.1]
  have hcyc : (W₁.disjointUnion W₂).IsCycle (c₂.map inrEdge) := by
    refine isCycle_of_getElem_local hne ?_ ?_
    · intro t ht
      have ht' : t + 1 < c₂.length := by simpa using ht
      rw [List.getElem_map, List.getElem_map, disjointUnion_target_inr, disjointUnion_source_inr,
        (isCycle_getElem_local hc₂.1).1 t ht']
    · have hsub : (c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))).length - 1 = c₂.length - 1 := by simp
      simp only [hsub, List.getElem_map]
      rw [disjointUnion_target_inr, disjointUnion_source_inr, (isCycle_getElem_local hc₂.1).2]
  have hnodup : ((c₂.map inrEdge).map (W₁.disjointUnion W₂).source).Nodup := by
    rw [List.map_map]
    have hfn : ((W₁.disjointUnion W₂).source ∘ (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))) =
        (fun cfg : OneMarkerCfg Alph₂ Z₂ =>
          (⟨cfg.left.map Sum.inr, Sum.inr cfg.marker, cfg.right.map Sum.inr⟩ :
            OneMarkerCfg (Alph₁ ⊕ Alph₂) (Z₁ ⊕ Z₂))) ∘ W₂.source := by
      ext e
      exact disjointUnion_source_inr W₁ W₂ e
    rw [hfn, ← List.map_map]
    refine hc₂.2.map ?_
    rintro ⟨l₁, z₁, r₁⟩ ⟨l₂, z₂, r₂⟩ h
    simp only [OneMarkerCfg.mk.injEq, Sum.inr.injEq] at h
    rcases h with ⟨hl, rfl, hr⟩
    rw [List.map_injective_iff.mpr Sum.inr_injective hl,
      List.map_injective_iff.mpr Sum.inr_injective hr]
  exact ⟨hcyc, hnodup⟩

lemma disjointUnion_cycleProduct_inl
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (c₁ : List (List Alph₁ × RuleIdx₁ × List Alph₁)) :
    (W₁.disjointUnion W₂).cycleProduct
        ((c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))).map fun e => e.2.1) =
      W₁.cycleProduct (c₁.map fun e => e.2.1) := by
  rw [show ((c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))).map
        (fun e : List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂) => e.2.1)) =
      (c₁.map fun e => e.2.1).map (Sum.inl : RuleIdx₁ → RuleIdx₁ ⊕ RuleIdx₂) by
    rw [List.map_map, List.map_map]; rfl]
  induction (c₁.map fun e => e.2.1) using List.reverseRecOn with
  | nil => simp [WeightedRewriteSystem.cycleProduct]
  | append_singleton l ρ ih =>
    rw [List.map_append, List.map_singleton, cycleProduct_concat, cycleProduct_concat, ih]
    rfl

lemma disjointUnion_cycleProduct_inr
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (c₂ : List (List Alph₂ × RuleIdx₂ × List Alph₂)) :
    (W₁.disjointUnion W₂).cycleProduct
        ((c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))).map fun e => e.2.1) =
      W₂.cycleProduct (c₂.map fun e => e.2.1) := by
  rw [show ((c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))).map
        (fun e : List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂) => e.2.1)) =
      (c₂.map fun e => e.2.1).map (Sum.inr : RuleIdx₂ → RuleIdx₁ ⊕ RuleIdx₂) by
    rw [List.map_map, List.map_map]; rfl]
  induction (c₂.map fun e => e.2.1) using List.reverseRecOn with
  | nil => simp [WeightedRewriteSystem.cycleProduct]
  | append_singleton l ρ ih =>
    rw [List.map_append, List.map_singleton, cycleProduct_concat, cycleProduct_concat, ih]
    rfl

private def cutPos {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) : ℕ :=
  (W.source e).left.length

private lemma cutPos_bounds {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) :
    e.1.length ≤ cutPos W e ∧ cutPos W e ≤ e.1.length + 1 := by
  simp only [cutPos, WeightedRewriteSystem.source]
  split_ifs <;> simp

private lemma cutPos_succ_bounds {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {e₁ e₂ : List Alph × RuleIdx × List Alph} (h : W.target e₁ = W.source e₂) :
    e₁.1.length ≤ cutPos W e₂ ∧ cutPos W e₂ ≤ e₁.1.length + 1 := by
  have hl := congrArg OneMarkerCfg.left h
  simp only [cutPos, ← hl, WeightedRewriteSystem.target]
  split_ifs <;> simp

private def tapeOf {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) : List Alph :=
  (W.source e).left ++ (W.source e).right

private lemma tapeOf_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) :
    tapeOf W e = e.1 ++ [(W.lhs e.2.1).tape] ++ e.2.2 := by
  simp only [tapeOf, WeightedRewriteSystem.source]
  split_ifs <;> simp [List.append_assoc]

private lemma tapeOf_target_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) :
    (W.target e).left ++ (W.target e).right = e.1 ++ [(W.rhs e.2.1).tape] ++ e.2.2 := by
  simp only [WeightedRewriteSystem.target]
  split_ifs <;> simp [List.append_assoc]

private lemma tapeOf_length {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) :
    (tapeOf W e).length = e.1.length + 1 + e.2.2.length := by
  rw [tapeOf_eq]; simp; omega

private lemma tapeOf_step_eq_of_ne {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {e₁ e₂ : List Alph × RuleIdx × List Alph} (h : W.target e₁ = W.source e₂) :
    (tapeOf W e₂).length = (tapeOf W e₁).length ∧
    ∀ j (hj₁ : j < (tapeOf W e₁).length) (hj₂ : j < (tapeOf W e₂).length),
      j ≠ e₁.1.length → (tapeOf W e₂)[j]'hj₂ = (tapeOf W e₁)[j]'hj₁ := by
  have htgt : tapeOf W e₂ = (W.target e₁).left ++ (W.target e₁).right := by
    simp [tapeOf, h]
  rw [htgt, tapeOf_target_eq, tapeOf_eq]
  refine ⟨by simp, fun j hj₁ hj₂ hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj_e : j < e₁.1.length := hlt
    have h1 : (e₁.1 ++ [(W.rhs e₁.2.1).tape] ++ e₁.2.2)[j]'(by simp at hj₂ ⊢; exact hj₂) =
        e₁.1[j]'hj_e := by
      have ha := getElem_congr_list (List.append_assoc e₁.1 [(W.rhs e₁.2.1).tape] e₁.2.2)
        (by simp at hj₂ ⊢; exact hj₂) (by simp at hj₂ ⊢; exact hj₂)
      exact ha.trans (List.getElem_append_left hj_e)
    have h2 : (e₁.1 ++ [(W.lhs e₁.2.1).tape] ++ e₁.2.2)[j]'(by simp at hj₁ ⊢; exact hj₁) =
        e₁.1[j]'hj_e := by
      have ha := getElem_congr_list (List.append_assoc e₁.1 [(W.lhs e₁.2.1).tape] e₁.2.2)
        (by simp at hj₁ ⊢; exact hj₁) (by simp at hj₁ ⊢; exact hj₁)
      exact ha.trans (List.getElem_append_left hj_e)
    exact h1.trans h2.symm
  · have hge : (e₁.1 ++ [(W.rhs e₁.2.1).tape]).length ≤ j := by simp; omega
    have hge' : (e₁.1 ++ [(W.lhs e₁.2.1).tape]).length ≤ j := by simp; omega
    have h1 : (e₁.1 ++ [(W.rhs e₁.2.1).tape] ++ e₁.2.2)[j]'(by simp at hj₂ ⊢; exact hj₂) =
        e₁.2.2[j - (e₁.1 ++ [(W.rhs e₁.2.1).tape]).length]'(by simp at hj₂ ⊢; omega) :=
      List.getElem_append_right hge
    have h2 : (e₁.1 ++ [(W.lhs e₁.2.1).tape] ++ e₁.2.2)[j]'(by simp at hj₁ ⊢; exact hj₁) =
        e₁.2.2[j - (e₁.1 ++ [(W.lhs e₁.2.1).tape]).length]'(by simp at hj₁ ⊢; omega) :=
      List.getElem_append_right hge'
    rw [h1, h2]
    congr 1
    simp

private lemma forall_tape_of_isCoreCycle {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {P : Alph → Prop}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCoreCycle c)
    (hpat : ∀ e ∈ c, P (W.lhs e.2.1).tape ∧ P (W.rhs e.2.1).tape) :
    ∀ e ∈ c, (∀ a ∈ e.1, P a) ∧ (∀ a ∈ e.2.2, P a) := by
  have hcyc := hc.1.1
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hcyc.1
  have hlink := (isCycle_getElem_local hcyc).1
  have hwrap := (isCycle_getElem_local hcyc).2
  have hL_const : ∀ t (ht : t < c.length),
      (tapeOf W (c[t]'ht)).length = (tapeOf W (c[0]'hpos)).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [(tapeOf_step_eq_of_ne W (hlink t ht)).1, ih (by omega)]
  let L : ℕ := (tapeOf W (c[0]'hpos)).length
  have hL_pos : 0 < L := by simp [L, tapeOf_length]
  rcases hc.2.1 with ⟨eL, heL, heL_nil⟩
  rcases hc.2.2 with ⟨eR, heR, heR_nil⟩
  obtain ⟨iL, hiL, rfl⟩ := List.mem_iff_getElem.mp heL
  obtain ⟨iR, hiR, rfl⟩ := List.mem_iff_getElem.mp heR
  have hcut_L : cutPos W (c[iL]'hiL) ≤ 1 := by
    have hb := (cutPos_bounds W (c[iL]'hiL)).2
    rw [heL_nil, List.length_nil] at hb
    exact hb
  have hcut_R : L - 1 ≤ cutPos W (c[iR]'hiR) := by
    have hb := (cutPos_bounds W (c[iR]'hiR)).1
    have hlenR := hL_const iR hiR
    rw [tapeOf_length, heR_nil, List.length_nil, add_zero] at hlenR
    omega
  have hstep_hit : ∀ j : ℕ, 0 < j → j < L - 1 → ∃ t, ∃ ht : t < c.length,
      (c[t]'ht).1.length = j := by
    intro j hj0 hjL
    let seq : ℕ → ℕ := fun d => (iL + d) % c.length
    have hseq_step : ∀ d, W.target (c[seq d]'(Nat.mod_lt _ hpos)) =
        W.source (c[seq (d + 1)]'(Nat.mod_lt _ hpos)) := by
      intro d
      by_cases hlt1 : seq d + 1 < c.length
      · have hm : seq (d + 1) = seq d + 1 := by
          dsimp only [seq]
          rw [← Nat.add_assoc, Nat.add_mod (iL + d) 1]
          rw [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
          exact Nat.mod_eq_of_lt hlt1
        have := hlink (seq d) (by dsimp only [seq] at hlt1; exact hlt1)
        simpa [hm] using this
      · have heq : seq d = c.length - 1 := by
          dsimp only [seq] at hlt1 ⊢
          have := Nat.mod_lt (iL + d) hpos
          omega
        have hm : seq (d + 1) = 0 := by
          dsimp only [seq]
          have h1 := Nat.add_mod (iL + d) 1 c.length
          rw [← Nat.add_assoc, h1]
          change ((iL + d) % c.length + 1 % c.length) % c.length = 0
          rw [show (iL + d) % c.length = c.length - 1 from heq]
          by_cases hc1 : c.length = 1
          · simp [hc1]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < c.length),
              show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
        simpa [heq, hm] using hwrap
    let dR := (iR + c.length - iL) % c.length
    have hseq_R : seq dR = iR := by
      dsimp only [seq, dR]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iL + (iR + c.length - iL) = iR + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hiR]
    have hseq_0 : seq 0 = iL := by
      dsimp only [seq]; simp [Nat.mod_eq_of_lt hiL]
    have hex_ge : ∃ d ≤ dR, j + 1 ≤ cutPos W (c[seq d]'(Nat.mod_lt _ hpos)) := by
      refine ⟨dR, le_rfl, ?_⟩
      simp only [hseq_R]
      omega
    let dMin := Nat.find hex_ge
    have hdMin_le : dMin ≤ dR := (Nat.find_spec hex_ge).1
    have hdMin_ge : j + 1 ≤ cutPos W (c[seq dMin]'(Nat.mod_lt _ hpos)) :=
      (Nat.find_spec hex_ge).2
    have hdMin_pos : 0 < dMin := by
      by_contra h0
      have hd0 : dMin = 0 := by omega
      simp only [hd0, hseq_0] at hdMin_ge
      omega
    let dPrev := dMin - 1
    have hdPrev_lt : cutPos W (c[seq dPrev]'(Nat.mod_lt _ hpos)) ≤ j := by
      have hnot := Nat.find_min hex_ge (by omega : dPrev < dMin)
      by_contra hgt
      apply hnot
      exact ⟨by omega, by omega⟩
    have h1 := (cutPos_bounds W (c[seq dPrev]'(Nat.mod_lt _ hpos))).1
    have h2 := (cutPos_succ_bounds W (hseq_step dPrev)).2
    have heq_succ : seq (dPrev + 1) = seq dMin := by
      congr 1; omega
    simp only [heq_succ] at h2
    exact ⟨seq dPrev, Nat.mod_lt _ hpos, by omega⟩
  have hall_hit : ∀ j : ℕ, j < L → ∃ t, ∃ ht : t < c.length,
      (c[t]'ht).1.length = j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨iL, hiL, by rw [heL_nil, List.length_nil]⟩
    · by_cases hjL : j = L - 1
      · subst hjL
        have hlenR := hL_const iR hiR
        rw [tapeOf_length, heR_nil, List.length_nil, add_zero] at hlenR
        exact ⟨iR, hiR, by omega⟩
      · exact hstep_hit j (by omega) (by omega)
  have hall_tape_P : ∀ (t : ℕ) (ht : t < c.length) (j : ℕ) (hj : j < (tapeOf W (c[t]'ht)).length),
      P ((tapeOf W (c[t]'ht))[j]'hj) := by
    intro t ht j hj
    have hjL : j < L := by dsimp only [L]; rw [← hL_const t ht]; exact hj
    obtain ⟨t₁, ht₁, hlen₁⟩ := hall_hit j hjL
    let walk : ℕ → ℕ := fun d => (t₁ + d) % c.length
    have hwalk_step : ∀ d, W.target (c[walk d]'(Nat.mod_lt _ hpos)) =
        W.source (c[walk (d + 1)]'(Nat.mod_lt _ hpos)) := by
      intro d
      by_cases hlt1 : walk d + 1 < c.length
      · have hm : walk (d + 1) = walk d + 1 := by
          dsimp only [walk]
          rw [← Nat.add_assoc, Nat.add_mod (t₁ + d) 1, Nat.mod_eq_of_lt (by omega : 1 < c.length)]
          exact Nat.mod_eq_of_lt hlt1
        have := hlink (walk d) (by dsimp only [walk] at hlt1; exact hlt1)
        simpa [hm] using this
      · have heq : walk d = c.length - 1 := by
          dsimp only [walk] at hlt1 ⊢
          have := Nat.mod_lt (t₁ + d) hpos
          omega
        have hm : walk (d + 1) = 0 := by
          dsimp only [walk]
          have h1 := Nat.add_mod (t₁ + d) 1 c.length
          rw [← Nat.add_assoc, h1]
          change ((t₁ + d) % c.length + 1 % c.length) % c.length = 0
          rw [show (t₁ + d) % c.length = c.length - 1 from heq]
          by_cases hc1 : c.length = 1
          · simp [hc1]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < c.length),
              show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
        simpa [heq, hm] using hwrap
    have hwalk_P : ∀ d : ℕ, ∃ hd : j < (tapeOf W (c[walk d]'(Nat.mod_lt _ hpos))).length,
        P ((tapeOf W (c[walk d]'(Nat.mod_lt _ hpos)))[j]'hd) := by
      intro d
      have hd_len : j < (tapeOf W (c[walk d]'(Nat.mod_lt _ hpos))).length := by
        rw [hL_const]; exact hjL
      refine ⟨hd_len, ?_⟩
      induction d with
      | zero =>
        have hw0 : walk 0 = t₁ := by simp [walk, Nat.mod_eq_of_lt ht₁]
        have heq_t1 : (tapeOf W (c[t₁]'ht₁))[j]'(by rw [hL_const]; exact hjL) =
            (W.lhs (c[t₁]'ht₁).2.1).tape := by
          have hlt_len : j < ((c[t₁]'ht₁).1 ++ [(W.lhs (c[t₁]'ht₁).2.1).tape] ++ (c[t₁]'ht₁).2.2).length := by
            rw [← tapeOf_eq, hL_const]; exact hjL
          have hidx : ((c[t₁]'ht₁).1 ++ [(W.lhs (c[t₁]'ht₁).2.1).tape] ++ (c[t₁]'ht₁).2.2)[j]'hlt_len =
              (W.lhs (c[t₁]'ht₁).2.1).tape := by
            have h1 : ((c[t₁]'ht₁).1 ++ [(W.lhs (c[t₁]'ht₁).2.1).tape] ++ (c[t₁]'ht₁).2.2)[j]'hlt_len =
                ((c[t₁]'ht₁).1 ++ [(W.lhs (c[t₁]'ht₁).2.1).tape])[j]'(by simp [hlen₁]) :=
              List.getElem_append_left (by simp [hlen₁])
            have h2 : ((c[t₁]'ht₁).1 ++ [(W.lhs (c[t₁]'ht₁).2.1).tape])[j]'(by simp [hlen₁]) =
                [(W.lhs (c[t₁]'ht₁).2.1).tape][j - (c[t₁]'ht₁).1.length]'(by simp [hlen₁]) :=
              List.getElem_append_right (by omega)
            rw [h1, h2]
            simp [hlen₁]
          exact (getElem_congr_list (tapeOf_eq W (c[t₁]'ht₁)) _ hlt_len).trans hidx
        have hpat₁ := (hpat _ (List.getElem_mem ht₁)).1
        simpa [hw0, heq_t1] using hpat₁
      | succ d ih =>
        have hs_len : j < (tapeOf W (c[walk d]'(Nat.mod_lt _ hpos))).length := by
          rw [hL_const]; exact hjL
        by_cases hhit : (c[walk d]'(Nat.mod_lt _ hpos)).1.length = j
        · have htgt : tapeOf W (c[walk (d + 1)]'(Nat.mod_lt _ hpos)) =
              (W.target (c[walk d]'(Nat.mod_lt _ hpos))).left ++
              (W.target (c[walk d]'(Nat.mod_lt _ hpos))).right := by
            simp [tapeOf, hwalk_step d]
          have hlt_tgt : j < ((c[walk d]'(Nat.mod_lt _ hpos)).1 ++
              [(W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape] ++
              (c[walk d]'(Nat.mod_lt _ hpos)).2.2).length := by
            rw [← tapeOf_target_eq, ← htgt]; exact hd_len
          have hidx : ((c[walk d]'(Nat.mod_lt _ hpos)).1 ++
              [(W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape] ++
              (c[walk d]'(Nat.mod_lt _ hpos)).2.2)[j]'hlt_tgt =
              (W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape := by
            have h1 : ((c[walk d]'(Nat.mod_lt _ hpos)).1 ++
                [(W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape] ++
                (c[walk d]'(Nat.mod_lt _ hpos)).2.2)[j]'hlt_tgt =
                ((c[walk d]'(Nat.mod_lt _ hpos)).1 ++
                [(W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape])[j]'(by simp [hhit]) :=
              List.getElem_append_left (by simp [hhit])
            have h2 : ((c[walk d]'(Nat.mod_lt _ hpos)).1 ++
                [(W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape])[j]'(by simp [hhit]) =
                [(W.rhs (c[walk d]'(Nat.mod_lt _ hpos)).2.1).tape][j - (c[walk d]'(Nat.mod_lt _ hpos)).1.length]'(by simp [hhit]) :=
              List.getElem_append_right (by omega)
            rw [h1, h2]
            simp [hhit]
          have hpat_d := (hpat _ (List.getElem_mem (Nat.mod_lt (t₁ + d) hpos))).2
          have hc_eq := getElem_congr_list (htgt.trans (tapeOf_target_eq W _)) hd_len hlt_tgt
          rw [hc_eq, hidx]
          exact hpat_d
        · rw [(tapeOf_step_eq_of_ne W (hwalk_step d)).2 j hs_len hd_len (Ne.symm hhit)]
          exact ih hs_len
    let dt := (t + c.length - t₁) % c.length
    have hdt : walk dt = t := by
      dsimp only [walk, dt]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show t₁ + (t + c.length - t₁) = t + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    obtain ⟨hd_len, hP⟩ := hwalk_P dt
    simp only [hdt] at hP
    exact hP
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
  constructor
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have hlt_tape : j < (tapeOf W (c[t]'ht)).length := by
      rw [tapeOf_length]; omega
    have hP := hall_tape_P t ht j hlt_tape
    have heq : (tapeOf W (c[t]'ht))[j]'hlt_tape = (c[t]'ht).1[j]'hj := by
      have hlt' : j < ((c[t]'ht).1 ++ [(W.lhs (c[t]'ht).2.1).tape] ++ (c[t]'ht).2.2).length := by
        rw [← tapeOf_eq]; exact hlt_tape
      have h1 := getElem_congr_list (tapeOf_eq W (c[t]'ht)) hlt_tape hlt'
      have h2 : ((c[t]'ht).1 ++ [(W.lhs (c[t]'ht).2.1).tape] ++ (c[t]'ht).2.2)[j]'hlt' =
          ((c[t]'ht).1 ++ [(W.lhs (c[t]'ht).2.1).tape])[j]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      have h3 : ((c[t]'ht).1 ++ [(W.lhs (c[t]'ht).2.1).tape])[j]'(by simp; omega) =
          (c[t]'ht).1[j]'hj :=
        List.getElem_append_left hj
      exact h1.trans (h2.trans h3)
    rwa [heq] at hP
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    let k := (c[t]'ht).1.length + 1 + j
    have hlt_tape : k < (tapeOf W (c[t]'ht)).length := by
      rw [tapeOf_length]; omega
    have hP := hall_tape_P t ht k hlt_tape
    have heq : (tapeOf W (c[t]'ht))[k]'hlt_tape = (c[t]'ht).2.2[j]'hj := by
      have hlt' : k < ((c[t]'ht).1 ++ [(W.lhs (c[t]'ht).2.1).tape] ++ (c[t]'ht).2.2).length := by
        rw [← tapeOf_eq]; exact hlt_tape
      have h1 := getElem_congr_list (tapeOf_eq W (c[t]'ht)) hlt_tape hlt'
      rw [h1]
      have hge : ((c[t]'ht).1 ++ [(W.lhs (c[t]'ht).2.1).tape]).length ≤ k := by simp [k]
      rw [List.getElem_append_right hge]
      congr 1
      simp [k]
    rwa [heq] at hP

theorem disjointUnion_isCoreCycle_iff
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K] {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (c : List (List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂))) :
    (W₁.disjointUnion W₂).IsCoreCycle c ↔
      (∃ c₁, W₁.IsCoreCycle c₁ ∧ c = c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))) ∨
      (∃ c₂, W₂.IsCoreCycle c₂ ∧ c = c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))) := by
  let W := W₁.disjointUnion W₂
  constructor
  · intro hc
    have hcyc := hc.1.1
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hcyc.1
    have hlink := (isCycle_getElem_local hcyc).1
    have hstep_tag : ∀ e₁ e₂, W.target e₁ = W.source e₂ →
        (∃ ρ₁ ρ₂, e₁.2.1 = Sum.inl ρ₁ ∧ e₂.2.1 = Sum.inl ρ₂) ∨
        (∃ ρ₁ ρ₂, e₁.2.1 = Sum.inr ρ₁ ∧ e₂.2.1 = Sum.inr ρ₂) := by
      intro e₁ e₂ h
      rcases h1 : e₁.2.1 with ρ₁ | ρ₁ <;> rcases h2 : e₂.2.1 with ρ₂ | ρ₂
      · exact Or.inl ⟨ρ₁, ρ₂, rfl, rfl⟩
      · exfalso
        have hm := congrArg OneMarkerCfg.marker h
        by_cases hmr₁ : (W₁.rhs ρ₁).markerRight = true <;>
          by_cases hmr₂ : (W₂.lhs ρ₂).markerRight = true <;>
          simp [W, WeightedRewriteSystem.target, WeightedRewriteSystem.source,
            WeightedRewriteSystem.disjointUnion, h1, h2, hmr₁, hmr₂] at hm
      · exfalso
        have hm := congrArg OneMarkerCfg.marker h
        by_cases hmr₁ : (W₂.rhs ρ₁).markerRight = true <;>
          by_cases hmr₂ : (W₁.lhs ρ₂).markerRight = true <;>
          simp [W, WeightedRewriteSystem.target, WeightedRewriteSystem.source,
            WeightedRewriteSystem.disjointUnion, h1, h2, hmr₁, hmr₂] at hm
      · exact Or.inr ⟨ρ₁, ρ₂, rfl, rfl⟩
    have h0_tag : (∃ ρ₀, (c[0]'hpos).2.1 = Sum.inl ρ₀) ∨ (∃ ρ₀, (c[0]'hpos).2.1 = Sum.inr ρ₀) := by
      cases h : (c[0]'hpos).2.1 with
      | inl ρ₀ => exact Or.inl ⟨ρ₀, rfl⟩
      | inr ρ₀ => exact Or.inr ⟨ρ₀, rfl⟩
    rcases h0_tag with ⟨ρ₀, hρ₀⟩ | ⟨ρ₀, hρ₀⟩
    · have hall_tag : ∀ e ∈ c, ∃ ρ, e.2.1 = Sum.inl ρ := by
        have hall_t : ∀ t (ht : t < c.length), ∃ ρ, (c[t]'ht).2.1 = Sum.inl ρ := by
          intro t
          induction t with
          | zero => intro _; exact ⟨ρ₀, hρ₀⟩
          | succ t ih =>
            intro ht
            obtain ⟨ρ, hρ⟩ := ih (by omega)
            rcases hstep_tag _ _ (hlink t ht) with ⟨_, ρ', _, hρ'⟩ | ⟨_, _, hbad, _⟩
            · exact ⟨ρ', hρ'⟩
            · rw [hρ] at hbad; cases hbad
        intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
        exact hall_t t ht
      have hall_tape := forall_tape_of_isCoreCycle W
        (P := fun x : Alph₁ ⊕ Alph₂ => ∃ a : Alph₁, x = Sum.inl a) hc
        (fun e he => by
          obtain ⟨ρ, hρ⟩ := hall_tag e he
          simp [W, WeightedRewriteSystem.disjointUnion, hρ])
      have hex_edges : ∀ e ∈ c, ∃ e₁ : List Alph₁ × RuleIdx₁ × List Alph₁, e = inlEdge e₁ := by
        intro e he
        obtain ⟨ρ, hρ⟩ := hall_tag e he
        obtain ⟨u₁, hu₁⟩ := exists_map_inl_of_forall e.1 (hall_tape e he).1
        obtain ⟨v₁, hv₁⟩ := exists_map_inl_of_forall e.2.2 (hall_tape e he).2
        refine ⟨(u₁, ρ, v₁), ?_⟩
        ext <;> simp [inlEdge, hu₁, hρ, hv₁]
      let rec list_lift_inl : ∀ l : List (List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂)),
          (∀ e ∈ l, ∃ e₁, e = inlEdge e₁) → ∃ l₁ : List (List Alph₁ × RuleIdx₁ × List Alph₁), l = l₁.map inlEdge
        | [], _ => ⟨[], rfl⟩
        | e :: xs, h => by
          obtain ⟨e₁, he₁⟩ := h e (by simp)
          obtain ⟨l₁, hl₁⟩ := list_lift_inl xs (fun e' he' => h e' (by simp [he']))
          exact ⟨e₁ :: l₁, by simp [he₁, hl₁]⟩
      obtain ⟨c₁, rfl⟩ := list_lift_inl c hex_edges
      refine Or.inl ⟨c₁, ?_, rfl⟩
      have hc₁_ne : c₁ ≠ [] := by intro h0; apply hcyc.1; simp [h0]
      have hcyc₁ : W₁.IsCycle c₁ := by
        refine isCycle_of_getElem_local hc₁_ne ?_ ?_
        · intro t ht
          have ht' : t + 1 < (c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))).length := by
            simpa using ht
          have hs := (isCycle_getElem_local hc.1.1).1 t ht'
          simp only [List.getElem_map] at hs
          rw [disjointUnion_target_inl, disjointUnion_source_inl, OneMarkerCfg.mk.injEq] at hs
          exact oneMarkerCfg_ext
            (List.map_injective_iff.mpr Sum.inl_injective hs.1)
            (Sum.inl.inj hs.2.1)
            (List.map_injective_iff.mpr Sum.inl_injective hs.2.2)
        · have hs := (isCycle_getElem_local hc.1.1).2
          have hsub : (c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))).length - 1 =
              c₁.length - 1 := by simp
          simp only [hsub, List.getElem_map] at hs
          rw [disjointUnion_target_inl, disjointUnion_source_inl, OneMarkerCfg.mk.injEq] at hs
          exact oneMarkerCfg_ext
            (List.map_injective_iff.mpr Sum.inl_injective hs.1)
            (Sum.inl.inj hs.2.1)
            (List.map_injective_iff.mpr Sum.inl_injective hs.2.2)
      have hnodup₁ : (c₁.map W₁.source).Nodup := by
        have hnd := hc.1.2
        rw [List.map_map] at hnd
        have hfn : (W.source ∘ (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))) =
            (fun cfg : OneMarkerCfg Alph₁ Z₁ =>
              (⟨cfg.left.map Sum.inl, Sum.inl cfg.marker, cfg.right.map Sum.inl⟩ :
                OneMarkerCfg (Alph₁ ⊕ Alph₂) (Z₁ ⊕ Z₂))) ∘ W₁.source := by
          ext e; exact disjointUnion_source_inl W₁ W₂ e
        rw [hfn, ← List.map_map] at hnd
        exact List.Nodup.of_map _ hnd
      refine ⟨⟨hcyc₁, hnodup₁⟩, ?_, ?_⟩
      · rcases hc.2.1 with ⟨e, he, he1⟩
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
        exact ⟨e₁, he₁, by simpa [inlEdge] using he1⟩
      · rcases hc.2.2 with ⟨e, he, he2⟩
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
        exact ⟨e₁, he₁, by simpa [inlEdge] using he2⟩
    · have hall_tag : ∀ e ∈ c, ∃ ρ, e.2.1 = Sum.inr ρ := by
        have hall_t : ∀ t (ht : t < c.length), ∃ ρ, (c[t]'ht).2.1 = Sum.inr ρ := by
          intro t
          induction t with
          | zero => intro _; exact ⟨ρ₀, hρ₀⟩
          | succ t ih =>
            intro ht
            obtain ⟨ρ, hρ⟩ := ih (by omega)
            rcases hstep_tag _ _ (hlink t ht) with ⟨_, _, hbad, _⟩ | ⟨_, ρ', _, hρ'⟩
            · rw [hρ] at hbad; cases hbad
            · exact ⟨ρ', hρ'⟩
        intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
        exact hall_t t ht
      have hall_tape := forall_tape_of_isCoreCycle W
        (P := fun x : Alph₁ ⊕ Alph₂ => ∃ b : Alph₂, x = Sum.inr b) hc
        (fun e he => by
          obtain ⟨ρ, hρ⟩ := hall_tag e he
          simp [W, WeightedRewriteSystem.disjointUnion, hρ])
      have hex_edges : ∀ e ∈ c, ∃ e₂ : List Alph₂ × RuleIdx₂ × List Alph₂, e = inrEdge e₂ := by
        intro e he
        obtain ⟨ρ, hρ⟩ := hall_tag e he
        obtain ⟨u₂, hu₂⟩ := exists_map_inr_of_forall e.1 (hall_tape e he).1
        obtain ⟨v₂, hv₂⟩ := exists_map_inr_of_forall e.2.2 (hall_tape e he).2
        refine ⟨(u₂, ρ, v₂), ?_⟩
        ext <;> simp [inrEdge, hu₂, hρ, hv₂]
      let rec list_lift_inr : ∀ l : List (List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂)),
          (∀ e ∈ l, ∃ e₂, e = inrEdge e₂) → ∃ l₂ : List (List Alph₂ × RuleIdx₂ × List Alph₂), l = l₂.map inrEdge
        | [], _ => ⟨[], rfl⟩
        | e :: xs, h => by
          obtain ⟨e₂, he₂⟩ := h e (by simp)
          obtain ⟨l₂, hl₂⟩ := list_lift_inr xs (fun e' he' => h e' (by simp [he']))
          exact ⟨e₂ :: l₂, by simp [he₂, hl₂]⟩
      obtain ⟨c₂, rfl⟩ := list_lift_inr c hex_edges
      refine Or.inr ⟨c₂, ?_, rfl⟩
      have hc₂_ne : c₂ ≠ [] := by intro h0; apply hcyc.1; simp [h0]
      have hcyc₂ : W₂.IsCycle c₂ := by
        refine isCycle_of_getElem_local hc₂_ne ?_ ?_
        · intro t ht
          have ht' : t + 1 < (c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))).length := by
            simpa using ht
          have hs := (isCycle_getElem_local hc.1.1).1 t ht'
          simp only [List.getElem_map] at hs
          rw [disjointUnion_target_inr, disjointUnion_source_inr, OneMarkerCfg.mk.injEq] at hs
          exact oneMarkerCfg_ext
            (List.map_injective_iff.mpr Sum.inr_injective hs.1)
            (Sum.inr.inj hs.2.1)
            (List.map_injective_iff.mpr Sum.inr_injective hs.2.2)
        · have hs := (isCycle_getElem_local hc.1.1).2
          have hsub : (c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))).length - 1 =
              c₂.length - 1 := by simp
          simp only [hsub, List.getElem_map] at hs
          rw [disjointUnion_target_inr, disjointUnion_source_inr, OneMarkerCfg.mk.injEq] at hs
          exact oneMarkerCfg_ext
            (List.map_injective_iff.mpr Sum.inr_injective hs.1)
            (Sum.inr.inj hs.2.1)
            (List.map_injective_iff.mpr Sum.inr_injective hs.2.2)
      have hnodup₂ : (c₂.map W₂.source).Nodup := by
        have hnd := hc.1.2
        rw [List.map_map] at hnd
        have hfn : (W.source ∘ (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))) =
            (fun cfg : OneMarkerCfg Alph₂ Z₂ =>
              (⟨cfg.left.map Sum.inr, Sum.inr cfg.marker, cfg.right.map Sum.inr⟩ :
                OneMarkerCfg (Alph₁ ⊕ Alph₂) (Z₁ ⊕ Z₂))) ∘ W₂.source := by
          ext e; exact disjointUnion_source_inr W₁ W₂ e
        rw [hfn, ← List.map_map] at hnd
        exact List.Nodup.of_map _ hnd
      refine ⟨⟨hcyc₂, hnodup₂⟩, ?_, ?_⟩
      · rcases hc.2.1 with ⟨e, he, he1⟩
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he
        exact ⟨e₂, he₂, by simpa [inrEdge] using he1⟩
      · rcases hc.2.2 with ⟨e, he, he2⟩
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he
        exact ⟨e₂, he₂, by simpa [inrEdge] using he2⟩
  · rintro (⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩)
    · refine ⟨disjointUnion_isSimpleCycle_of_left W₁ W₂ hc₁.1, ?_, ?_⟩
      · rcases hc₁.2.1 with ⟨e, he, he1⟩
        exact ⟨inlEdge e, List.mem_map_of_mem he, by simp [inlEdge, he1]⟩
      · rcases hc₁.2.2 with ⟨e, he, he2⟩
        exact ⟨inlEdge e, List.mem_map_of_mem he, by simp [inlEdge, he2]⟩
    · refine ⟨disjointUnion_isSimpleCycle_of_right W₁ W₂ hc₂.1, ?_, ?_⟩
      · rcases hc₂.2.1 with ⟨e, he, he1⟩
        exact ⟨inrEdge e, List.mem_map_of_mem he, by simp [inrEdge, he1]⟩
      · rcases hc₂.2.2 with ⟨e, he, he2⟩
        exact ⟨inrEdge e, List.mem_map_of_mem he, by simp [inrEdge, he2]⟩

private lemma exists_unique_isMinStart_rotate {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) :
    ∃! k : Fin c.length, W.IsMinStart (c.rotate k.1) := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
  have : Nonempty (Fin c.length) := ⟨⟨0, hpos⟩⟩
  let rankFn : Fin c.length → ℕ := fun k => cfgRank (W.source (c[k.1]'k.2))
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ rankFn Finset.univ_nonempty
  have hhead : ∀ (k : Fin c.length) (hne : c.rotate k.1 ≠ []),
      (c.rotate k.1).head hne = c[k.1]'k.2 := by
    intro k hne
    have h0 : (c.rotate k.1)[0]'(List.length_pos_of_ne_nil hne) = (c.rotate k.1).head hne :=
      (List.head_eq_getElem hne).symm
    rw [← h0]
    simp [List.getElem_rotate, Nat.mod_eq_of_lt k.2]
  have hmin₀ : W.IsMinStart (c.rotate k₀.1) := by
    have hne : c.rotate k₀.1 ≠ [] := by simp [hc.1.1]
    refine ⟨hne, fun e he => ?_⟩
    have he_c : e ∈ c := List.mem_rotate.mp (List.mem_of_mem_tail he)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_c
    have hne_idx : (⟨j, hj⟩ : Fin c.length) ≠ k₀ := by
      intro heq
      have hjk : j = k₀.1 := congrArg Fin.val heq
      have hnd : (c.rotate k₀.1).Nodup := List.Nodup.of_map W.source
        (by rw [List.map_rotate]; exact List.nodup_rotate.mpr hc.2)
      have hcons : (c.rotate k₀.1).head hne :: (c.rotate k₀.1).tail = c.rotate k₀.1 :=
        list_cons_head_tail hne
      rw [← hcons, List.nodup_cons] at hnd
      apply hnd.1
      have heq' : (c.rotate k₀.1).head hne = c[j]'hj := by
        rw [hhead k₀ hne]; congr 1; exact hjk.symm
      rw [heq']
      exact he
    have hne_rank : rankFn k₀ ≠ rankFn ⟨j, hj⟩ := by
      intro hreq
      have hsrc := cfgRank_injective hreq
      have hnd_src := List.nodup_iff_injective_getElem.mp hc.2
      have hk_eq : (⟨k₀.1, by simp [k₀.2]⟩ : Fin (c.map W.source).length) = ⟨j, by simp [hj]⟩ :=
        hnd_src (by simp only [List.getElem_map]; exact hsrc)
      exact hne_idx (Fin.ext (congrArg Fin.val hk_eq).symm)
    rw [hhead k₀ hne]
    exact lt_of_le_of_ne (hk₀ ⟨j, hj⟩ (Finset.mem_univ _)) hne_rank
  refine ⟨k₀, hmin₀, fun k hk => ?_⟩
  by_contra hne_k
  rcases hk with ⟨hne', hmin'⟩
  have hk₀_mem : c[k₀.1]'k₀.2 ∈ (c.rotate k.1).tail := by
    have hcons : (c.rotate k.1).head hne' :: (c.rotate k.1).tail = c.rotate k.1 :=
      list_cons_head_tail hne'
    have hin : c[k₀.1]'k₀.2 ∈ c.rotate k.1 := List.mem_rotate.mpr (List.getElem_mem k₀.2)
    rw [← hcons, List.mem_cons] at hin
    rcases hin with heq | htail
    · exfalso
      rw [hhead k hne'] at heq
      have hnd := List.nodup_iff_injective_getElem.mp (List.Nodup.of_map W.source hc.2)
      exact hne_k (Fin.ext (congrArg Fin.val (hnd heq.symm)))
    · exact htail
  have hlt := hmin' _ hk₀_mem
  rw [hhead k hne'] at hlt
  exact absurd hlt (not_lt_of_ge (hk₀ k (Finset.mem_univ _)))

private noncomputable def canonCoreOfSimple {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) :
    List (List Alph × RuleIdx × List Alph) :=
  c.rotate (Classical.choose (exists_unique_isMinStart_rotate W hc).exists).1

private lemma canonCoreOfSimple_congr {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c₁ c₂ : List (List Alph × RuleIdx × List Alph)} (h : c₁ = c₂)
    (hc₁ : W.IsSimpleCycle c₁) (hc₂ : W.IsSimpleCycle c₂) :
    canonCoreOfSimple W hc₁ = canonCoreOfSimple W hc₂ := by
  subst h; rfl

private lemma canonCoreOfSimple_isMinStart {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) :
    W.IsMinStart (canonCoreOfSimple W hc) :=
  Classical.choose_spec (exists_unique_isMinStart_rotate W hc).exists

private lemma canonCoreOfSimple_isCoreCycle {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCoreCycle c) :
    W.IsCoreCycle (canonCoreOfSimple W hc.1) := by
  refine ⟨⟨isCycle_rotate hc.1.1 _, ?_⟩, ?_, ?_⟩
  · dsimp only [canonCoreOfSimple]; rw [List.map_rotate]; exact List.nodup_rotate.mpr hc.1.2
  · rcases hc.2.1 with ⟨e, he, he1⟩
    exact ⟨e, List.mem_rotate.mpr he, he1⟩
  · rcases hc.2.2 with ⟨e, he, he2⟩
    exact ⟨e, List.mem_rotate.mpr he, he2⟩

private lemma canonCoreOfSimple_eq_self {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCanonCore c) :
    canonCoreOfSimple W hc.1.1 = c := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1.1.1
  have hk0 : Classical.choose (exists_unique_isMinStart_rotate W hc.1.1).exists = ⟨0, hpos⟩ :=
    (exists_unique_isMinStart_rotate W hc.1.1).unique
      (canonCoreOfSimple_isMinStart W hc.1.1) (by simpa using hc.2)
  simp [canonCoreOfSimple, hk0]

private lemma canonCoreOfSimple_rotate {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c) (m : ℕ)
    (hm : W.IsSimpleCycle (c.rotate m)) :
    canonCoreOfSimple W hm = canonCoreOfSimple W hc := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
  let k' := Classical.choose (exists_unique_isMinStart_rotate W hm).exists
  have hk'_min : W.IsMinStart ((c.rotate m).rotate k'.1) := canonCoreOfSimple_isMinStart W hm
  have hrot : (c.rotate m).rotate k'.1 = c.rotate ((m + k'.1) % c.length) := by
    rw [List.rotate_rotate, List.rotate_mod]
  rw [hrot] at hk'_min
  have hkeq : (⟨(m + k'.1) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length) =
      Classical.choose (exists_unique_isMinStart_rotate W hc).exists :=
    (exists_unique_isMinStart_rotate W hc).unique hk'_min (canonCoreOfSimple_isMinStart W hc)
  have hk_val : (m + k'.1) % c.length =
      (Classical.choose (exists_unique_isMinStart_rotate W hc).exists).1 :=
    congrArg Fin.val hkeq
  dsimp only [canonCoreOfSimple]
  rw [hrot, hk_val]

private lemma coreTapeLen_rotate_of_isCycle {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) (k : ℕ) :
    coreTapeLen (c.rotate k) = coreTapeLen c := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  have hlink := (isCycle_getElem_local hc).1
  have hconst : ∀ t (ht : t < c.length),
      (c[t]'ht).1.length + 1 + (c[t]'ht).2.2.length =
        (c[0]'hpos).1.length + 1 + (c[0]'hpos).2.2.length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [← tapeOf_length W (c[t + 1]'ht), (tapeOf_step_eq_of_ne W (hlink t ht)).1,
        tapeOf_length W (c[t]'(by omega)), ih (by omega)]
  cases hc0 : c with
  | nil => exact absurd hc0 hc.1
  | cons e₀ es =>
    have hne_rot : (e₀ :: es).rotate k ≠ [] := by simp
    cases hrot : (e₀ :: es).rotate k with
    | nil => exact absurd hrot hne_rot
    | cons er ers =>
      have her_mem : er ∈ c := by
        rw [hc0]; exact List.mem_rotate.mp (by rw [hrot]; exact List.mem_cons_self)
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp her_mem
      have hlen_t := hconst t ht
      have he₀_eq : c[0]'hpos = e₀ := by simp [hc0]
      rw [hteq, he₀_eq] at hlen_t
      simpa [coreTapeLen, edgeTapeLen] using hlen_t

private lemma coreTapeLen_inlEdge {Alph₁ RuleIdx₁ Alph₂ RuleIdx₂ : Type*}
    (c₁ : List (List Alph₁ × RuleIdx₁ × List Alph₁)) :
    coreTapeLen (c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂))) = coreTapeLen c₁ := by
  cases c₁ with
  | nil => simp [coreTapeLen]
  | cons e es => simp [coreTapeLen, edgeTapeLen, inlEdge]

private lemma coreTapeLen_inrEdge {Alph₁ RuleIdx₁ Alph₂ RuleIdx₂ : Type*}
    (c₂ : List (List Alph₂ × RuleIdx₂ × List Alph₂)) :
    coreTapeLen (c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁))) = coreTapeLen c₂ := by
  cases c₂ with
  | nil => simp [coreTapeLen]
  | cons e es => simp [coreTapeLen, edgeTapeLen, inrEdge]

theorem disjointUnion_coreCycleSeries
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    [Fintype Alph₁] [Fintype Z₁] [Fintype RuleIdx₁]
    [Fintype Alph₂] [Fintype Z₂] [Fintype RuleIdx₂]
    {r : ℕ}
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r) :
    coreCycleSeries (W₁.disjointUnion W₂) = coreCycleSeries W₁ + coreCycleSeries W₂ := by
  let W := W₁.disjointUnion W₂
  ext d
  rw [map_add, coeff_coreCycleSeries, coeff_coreCycleSeries, coeff_coreCycleSeries]
  suffices hnat : coreCycleCoeff W d = coreCycleCoeff W₁ d + coreCycleCoeff W₂ d by
    rw [hnat, Nat.cast_add]
  unfold coreCycleCoeff
  let S := (finite_canonCoreCycles_of_deg W d).toFinset
  let S₁ := (finite_canonCoreCycles_of_deg W₁ d).toFinset
  let S₂ := (finite_canonCoreCycles_of_deg W₂ d).toFinset
  have hin_S : ∀ {c}, c ∈ S ↔ W.IsCanonCore c ∧ coreTapeLen c + 1 = d := fun {c} =>
    Set.Finite.mem_toFinset _
  have hin_S₁ : ∀ {c₁}, c₁ ∈ S₁ ↔ W₁.IsCanonCore c₁ ∧ coreTapeLen c₁ + 1 = d := fun {c₁} =>
    Set.Finite.mem_toFinset _
  have hin_S₂ : ∀ {c₂}, c₂ ∈ S₂ ↔ W₂.IsCanonCore c₂ ∧ coreTapeLen c₂ + 1 = d := fun {c₂} =>
    Set.Finite.mem_toFinset _
  let fwd : S → S₁ ⊕ S₂ := fun ⟨c, hc⟩ =>
    let hc_prop := (hin_S.mp hc)
    if h : ∃ c₁, W₁.IsCoreCycle c₁ ∧ c = c₁.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) then
      let c₁ := h.choose
      have hc₁ : W₁.IsCoreCycle c₁ := h.choose_spec.1
      have hce : c = c₁.map inlEdge := h.choose_spec.2
      Sum.inl ⟨canonCoreOfSimple W₁ hc₁.1, hin_S₁.mpr ⟨⟨canonCoreOfSimple_isCoreCycle W₁ hc₁,
        canonCoreOfSimple_isMinStart W₁ hc₁.1⟩, by
          have hc₁_cyc : W₁.IsCycle c₁ := hc₁.1.1
          dsimp only [canonCoreOfSimple]
          rw [coreTapeLen_rotate_of_isCycle W₁ hc₁_cyc,
            ← coreTapeLen_inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂) c₁, ← hce]
          exact hc_prop.2⟩⟩
    else
      have h2 : ∃ c₂, W₂.IsCoreCycle c₂ ∧ c = c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) := by
        rcases (disjointUnion_isCoreCycle_iff W₁ W₂ c).mp hc_prop.1.1 with h1 | h2
        · exact absurd h1 h
        · exact h2
      let c₂ := h2.choose
      have hc₂ : W₂.IsCoreCycle c₂ := h2.choose_spec.1
      have hce : c = c₂.map inrEdge := h2.choose_spec.2
      Sum.inr ⟨canonCoreOfSimple W₂ hc₂.1, hin_S₂.mpr ⟨⟨canonCoreOfSimple_isCoreCycle W₂ hc₂,
        canonCoreOfSimple_isMinStart W₂ hc₂.1⟩, by
          have hc₂_cyc : W₂.IsCycle c₂ := hc₂.1.1
          dsimp only [canonCoreOfSimple]
          rw [coreTapeLen_rotate_of_isCycle W₂ hc₂_cyc,
            ← coreTapeLen_inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁) c₂, ← hce]
          exact hc_prop.2⟩⟩
  let bwd : S₁ ⊕ S₂ → S := fun x =>
    match x with
    | Sum.inl ⟨c₁, hc₁⟩ =>
      have hc₁_prop := hin_S₁.mp hc₁
      have hmap_core : W.IsCoreCycle (c₁.map inlEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inl ⟨c₁, hc₁_prop.1.1, rfl⟩)
      ⟨canonCoreOfSimple W hmap_core.1, hin_S.mpr ⟨⟨canonCoreOfSimple_isCoreCycle W hmap_core,
        canonCoreOfSimple_isMinStart W hmap_core.1⟩, by
          have hc_cyc : W.IsCycle (c₁.map inlEdge) := hmap_core.1.1
          dsimp only [canonCoreOfSimple]
          rw [coreTapeLen_rotate_of_isCycle W hc_cyc, coreTapeLen_inlEdge]
          exact hc₁_prop.2⟩⟩
    | Sum.inr ⟨c₂, hc₂⟩ =>
      have hc₂_prop := hin_S₂.mp hc₂
      have hmap_core : W.IsCoreCycle (c₂.map inrEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inr ⟨c₂, hc₂_prop.1.1, rfl⟩)
      ⟨canonCoreOfSimple W hmap_core.1, hin_S.mpr ⟨⟨canonCoreOfSimple_isCoreCycle W hmap_core,
        canonCoreOfSimple_isMinStart W hmap_core.1⟩, by
          have hc_cyc : W.IsCycle (c₂.map inrEdge) := hmap_core.1.1
          dsimp only [canonCoreOfSimple]
          rw [coreTapeLen_rotate_of_isCycle W hc_cyc, coreTapeLen_inrEdge]
          exact hc₂_prop.2⟩⟩
  have hleft : Function.LeftInverse bwd fwd := by
    rintro ⟨c, hc⟩
    have hc_prop := hin_S.mp hc
    dsimp only [fwd]
    split_ifs with h
    · dsimp only [bwd]
      ext1
      have hc₁ := h.choose_spec.1
      have hce := h.choose_spec.2
      let k := (Classical.choose (exists_unique_isMinStart_rotate W₁ hc₁.1).exists).1
      have hrot_map : (canonCoreOfSimple W₁ hc₁.1).map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) =
          c.rotate k := by
        rw [canonCoreOfSimple, List.map_rotate, ← hce]
      have hmap_core : W.IsCoreCycle ((canonCoreOfSimple W₁ hc₁.1).map inlEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr
          (Or.inl ⟨canonCoreOfSimple W₁ hc₁.1, canonCoreOfSimple_isCoreCycle W₁ hc₁, rfl⟩)
      have hrot_simp : W.IsSimpleCycle (c.rotate k) := by rw [← hrot_map]; exact hmap_core.1
      calc
        canonCoreOfSimple W hmap_core.1
          = canonCoreOfSimple W hrot_simp := canonCoreOfSimple_congr W hrot_map hmap_core.1 hrot_simp
        _ = canonCoreOfSimple W hc_prop.1.1.1 := canonCoreOfSimple_rotate W hc_prop.1.1.1 k hrot_simp
        _ = c := canonCoreOfSimple_eq_self W hc_prop.1
    · dsimp only [bwd]
      ext1
      have h2 : ∃ c₂, W₂.IsCoreCycle c₂ ∧ c = c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) := by
        rcases (disjointUnion_isCoreCycle_iff W₁ W₂ c).mp hc_prop.1.1 with h1 | h2
        · exact absurd h1 h
        · exact h2
      have hc₂ := h2.choose_spec.1
      have hce := h2.choose_spec.2
      let k := (Classical.choose (exists_unique_isMinStart_rotate W₂ hc₂.1).exists).1
      have hrot_map : (canonCoreOfSimple W₂ hc₂.1).map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) =
          c.rotate k := by
        rw [canonCoreOfSimple, List.map_rotate, ← hce]
      have hmap_core : W.IsCoreCycle ((canonCoreOfSimple W₂ hc₂.1).map inrEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr
          (Or.inr ⟨canonCoreOfSimple W₂ hc₂.1, canonCoreOfSimple_isCoreCycle W₂ hc₂, rfl⟩)
      have hrot_simp : W.IsSimpleCycle (c.rotate k) := by rw [← hrot_map]; exact hmap_core.1
      calc
        canonCoreOfSimple W hmap_core.1
          = canonCoreOfSimple W hrot_simp := canonCoreOfSimple_congr W hrot_map hmap_core.1 hrot_simp
        _ = canonCoreOfSimple W hc_prop.1.1.1 := canonCoreOfSimple_rotate W hc_prop.1.1.1 k hrot_simp
        _ = c := canonCoreOfSimple_eq_self W hc_prop.1
  have hright : Function.RightInverse bwd fwd := by
    rintro (⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩)
    · have hc₁_prop := hin_S₁.mp hc₁
      have hmap_core : W.IsCoreCycle (c₁.map inlEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inl ⟨c₁, hc₁_prop.1.1, rfl⟩)
      let c := canonCoreOfSimple W hmap_core.1
      have hce : ∃ c₁', W₁.IsCoreCycle c₁' ∧ c = c₁'.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) := by
        let k := (Classical.choose (exists_unique_isMinStart_rotate W hmap_core.1).exists).1
        refine ⟨c₁.rotate k, ⟨⟨isCycle_rotate hc₁_prop.1.1.1.1 k, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [List.map_rotate]; exact List.nodup_rotate.mpr hc₁_prop.1.1.1.2
        · rcases hc₁_prop.1.1.2.1 with ⟨e, he, he1⟩; exact ⟨e, List.mem_rotate.mpr he, he1⟩
        · rcases hc₁_prop.1.1.2.2 with ⟨e, he, he2⟩; exact ⟨e, List.mem_rotate.mpr he, he2⟩
        · simp [c, canonCoreOfSimple, k, List.map_rotate]
      dsimp only [bwd, fwd]
      rw [dite_eq_left hce]
      congr 1
      ext1
      let c₁' := hce.choose
      have hc₁' : W₁.IsCoreCycle c₁' := hce.choose_spec.1
      have hceq : c = c₁'.map inlEdge := hce.choose_spec.2
      let k := (Classical.choose (exists_unique_isMinStart_rotate W hmap_core.1).exists).1
      have hceq_rot : c₁'.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) = (c₁.rotate k).map inlEdge := by
        rw [← hceq]; simp [c, canonCoreOfSimple, k, List.map_rotate]
      have hc₁'_eq : c₁' = c₁.rotate k := List.map_injective_iff.mpr inlEdge_injective hceq_rot
      have hc₁_rot_simp : W₁.IsSimpleCycle (c₁.rotate k) := by rw [← hc₁'_eq]; exact hc₁'.1
      have hcanon_rot : canonCoreOfSimple W₁ hc₁'.1 = canonCoreOfSimple W₁ hc₁_rot_simp := by
        congr 1
      calc
        canonCoreOfSimple W₁ hc₁'.1
          = canonCoreOfSimple W₁ hc₁_rot_simp := hcanon_rot
        _ = canonCoreOfSimple W₁ hc₁_prop.1.1.1 := canonCoreOfSimple_rotate W₁ hc₁_prop.1.1.1 k hc₁_rot_simp
        _ = c₁ := canonCoreOfSimple_eq_self W₁ hc₁_prop.1
    · have hc₂_prop := hin_S₂.mp hc₂
      have hmap_core : W.IsCoreCycle (c₂.map inrEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inr ⟨c₂, hc₂_prop.1.1, rfl⟩)
      let c := canonCoreOfSimple W hmap_core.1
      have hce_not_inl : ¬ ∃ c₁', W₁.IsCoreCycle c₁' ∧
          c = c₁'.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) := by
        rintro ⟨c₁', hc₁', hceq⟩
        have hpos₁ : 0 < c₁'.length := List.length_pos_of_ne_nil hc₁'.1.1.1
        have hmem_c : inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂) (c₁'[0]'hpos₁) ∈ c := by
          rw [hceq]; exact List.mem_map_of_mem (List.getElem_mem _)
        have hmem_rot : inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂) (c₁'[0]'hpos₁) ∈
            c₂.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) := by
          dsimp only [c, canonCoreOfSimple] at hmem_c
          exact List.mem_rotate.mp hmem_c
        rcases List.mem_map.mp hmem_rot with ⟨e₂, _, heq⟩
        simp [inlEdge, inrEdge] at heq
      have hce : ∃ c₂', W₂.IsCoreCycle c₂' ∧ c = c₂'.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) := by
        let k := (Classical.choose (exists_unique_isMinStart_rotate W hmap_core.1).exists).1
        refine ⟨c₂.rotate k, ⟨⟨isCycle_rotate hc₂_prop.1.1.1.1 k, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [List.map_rotate]; exact List.nodup_rotate.mpr hc₂_prop.1.1.1.2
        · rcases hc₂_prop.1.1.2.1 with ⟨e, he, he1⟩; exact ⟨e, List.mem_rotate.mpr he, he1⟩
        · rcases hc₂_prop.1.1.2.2 with ⟨e, he, he2⟩; exact ⟨e, List.mem_rotate.mpr he, he2⟩
        · simp [c, canonCoreOfSimple, k, List.map_rotate]
      dsimp only [bwd, fwd]
      rw [dite_eq_right hce_not_inl]
      congr 1
      ext1
      let hc_prop := hin_S.mp (bwd (Sum.inr ⟨c₂, hc₂⟩)).2
      have h2_exists : ∃ c₂', W₂.IsCoreCycle c₂' ∧ c = c₂'.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) := by
        rcases (disjointUnion_isCoreCycle_iff W₁ W₂ c).mp hc_prop.1.1 with h1 | h2
        · exact absurd h1 hce_not_inl
        · exact h2
      let c₂' := h2_exists.choose
      have hc₂' : W₂.IsCoreCycle c₂' := h2_exists.choose_spec.1
      have hceq : c = c₂'.map inrEdge := h2_exists.choose_spec.2
      let k := (Classical.choose (exists_unique_isMinStart_rotate W hmap_core.1).exists).1
      have hceq_rot : c₂'.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) = (c₂.rotate k).map inrEdge := by
        rw [← hceq]; simp [c, canonCoreOfSimple, k, List.map_rotate]
      have hc₂'_eq : c₂' = c₂.rotate k := List.map_injective_iff.mpr inrEdge_injective hceq_rot
      have hc₂_rot_simp : W₂.IsSimpleCycle (c₂.rotate k) := by rw [← hc₂'_eq]; exact hc₂'.1
      have hcanon_rot : canonCoreOfSimple W₂ hc₂'.1 = canonCoreOfSimple W₂ hc₂_rot_simp := by
        congr 1
      calc
        canonCoreOfSimple W₂ hc₂'.1
          = canonCoreOfSimple W₂ hc₂_rot_simp := hcanon_rot
        _ = canonCoreOfSimple W₂ hc₂_prop.1.1.1 := canonCoreOfSimple_rotate W₂ hc₂_prop.1.1.1 k hc₂_rot_simp
        _ = c₂ := canonCoreOfSimple_eq_self W₂ hc₂_prop.1
  let eEquiv : S ≃ S₁ ⊕ S₂ := ⟨fwd, bwd, hleft, hright⟩
  have hsum_eq : (∑ c : S, Module.finrank K (coreEigenspace W c.1)) =
      ∑ x : S₁ ⊕ S₂, match x with
        | Sum.inl c₁ => Module.finrank K (coreEigenspace W₁ c₁.1)
        | Sum.inr c₂ => Module.finrank K (coreEigenspace W₂ c₂.1) := by
    refine (Fintype.sum_equiv eEquiv.symm _ _ fun x => ?_).symm
    rcases x with ⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩
    · have hc₁_prop := hin_S₁.mp hc₁
      have hmap_core : W.IsCoreCycle (c₁.map inlEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inl ⟨c₁, hc₁_prop.1.1, rfl⟩)
      have hrot_fin : Module.finrank K (coreEigenspace W (canonCoreOfSimple W hmap_core.1)) =
          Module.finrank K (coreEigenspace W (c₁.map inlEdge)) :=
        (rotateEigenspaceEquiv W (c₁.map inlEdge) _).symm.finrank_eq
      have hprod_fin : coreEigenspace W (c₁.map inlEdge) = coreEigenspace W₁ c₁ := by
        unfold coreEigenspace
        rw [disjointUnion_cycleProduct_inl]
      exact (hrot_fin.trans
        (congrArg (fun M : Submodule K (Fin r → K) => Module.finrank K M) hprod_fin)).symm
    · have hc₂_prop := hin_S₂.mp hc₂
      have hmap_core : W.IsCoreCycle (c₂.map inrEdge) :=
        (disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inr ⟨c₂, hc₂_prop.1.1, rfl⟩)
      have hrot_fin : Module.finrank K (coreEigenspace W (canonCoreOfSimple W hmap_core.1)) =
          Module.finrank K (coreEigenspace W (c₂.map inrEdge)) :=
        (rotateEigenspaceEquiv W (c₂.map inrEdge) _).symm.finrank_eq
      have hprod_fin : coreEigenspace W (c₂.map inrEdge) = coreEigenspace W₂ c₂ := by
        unfold coreEigenspace
        rw [disjointUnion_cycleProduct_inr]
      exact (hrot_fin.trans
        (congrArg (fun M : Submodule K (Fin r → K) => Module.finrank K M) hprod_fin)).symm
  have hL : (∑ c ∈ S, Module.finrank K (coreEigenspace W c)) =
      ∑ c : S, Module.finrank K (coreEigenspace W c.1) := (Finset.sum_coe_sort S _).symm
  have hR₁ : (∑ c₁ ∈ S₁, Module.finrank K (coreEigenspace W₁ c₁)) =
      ∑ c₁ : S₁, Module.finrank K (coreEigenspace W₁ c₁.1) := (Finset.sum_coe_sort S₁ _).symm
  have hR₂ : (∑ c₂ ∈ S₂, Module.finrank K (coreEigenspace W₂ c₂)) =
      ∑ c₂ : S₂, Module.finrank K (coreEigenspace W₂ c₂.1) := (Finset.sum_coe_sort S₂ _).symm
  rw [hL, hsum_eq, Fintype.sum_sum_type, ← hR₁, ← hR₂]

theorem disjointUnion_isFree_iff
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    [Fintype Alph₁] [Fintype Z₁] [Fintype RuleIdx₁]
    [Fintype Alph₂] [Fintype Z₂] [Fintype RuleIdx₂]
    [DecidableEq Alph₁] [DecidableEq Z₁] [DecidableEq RuleIdx₁]
    [DecidableEq Alph₂] [DecidableEq Z₂] [DecidableEq RuleIdx₂]
    {r : ℕ} (hr : 0 < r)
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (hout₁ : W₁.outdegLeOne) (hout₂ : W₂.outdegLeOne)
    (h1cell₁ : W₁.OneCellAcyclic) (h1cell₂ : W₂.OneCellAcyclic) :
    IsFreeAlgSubalgebra.{_, _, 0} (W₁.disjointUnion W₂).subalgebra ↔
      IsFreeAlgSubalgebra.{_, _, 0} W₁.subalgebra ∧
      IsFreeAlgSubalgebra.{_, _, 0} W₂.subalgebra := by
  have hout := disjointUnion_outdegLeOne W₁ W₂ hout₁ hout₂
  have h1c := disjointUnion_oneCellAcyclic W₁ W₂ h1cell₁ h1cell₂
  rw [weighted_rewrite_criterion hr (W₁.disjointUnion W₂) hout h1c,
    weighted_rewrite_criterion hr W₁ hout₁ h1cell₁,
    weighted_rewrite_criterion hr W₂ hout₂ h1cell₂]
  constructor
  · intro h
    refine ⟨fun c₁ hc₁ => ?_, fun c₂ hc₂ => ?_⟩
    · have hc' := h (c₁.map inlEdge) (disjointUnion_isSimpleCycle_of_left W₁ W₂ hc₁)
      rwa [disjointUnion_cycleProduct_inl] at hc'
    · have hc' := h (c₂.map inrEdge) (disjointUnion_isSimpleCycle_of_right W₁ W₂ hc₂)
      rwa [disjointUnion_cycleProduct_inr] at hc'
  · rintro ⟨h₁, h₂⟩ c hc
    obtain ⟨p, s, c₀, hc₀, rfl⟩ := exists_coreCycle_of_isSimpleCycle (W₁.disjointUnion W₂) hc
    have hmap_r : ((c₀.map (wrapEdge p s)).map fun e => e.2.1) = c₀.map fun e => e.2.1 := by
      rw [List.map_map]; rfl
    rw [hmap_r]
    rcases (disjointUnion_isCoreCycle_iff W₁ W₂ c₀).mp hc₀ with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
    · rw [disjointUnion_cycleProduct_inl]
      exact h₁ c₁ hc₁.1
    · rw [disjointUnion_cycleProduct_inr]
      exact h₂ c₂ hc₂.1

theorem disjointUnion_fp_iff
    {K Alph₁ Z₁ RuleIdx₁ Alph₂ Z₂ RuleIdx₂ : Type*} [Field K]
    [Fintype Alph₁] [Fintype Z₁] [Fintype RuleIdx₁]
    [Fintype Alph₂] [Fintype Z₂] [Fintype RuleIdx₂]
    [DecidableEq Alph₁] [DecidableEq Z₁] [DecidableEq RuleIdx₁]
    [DecidableEq Alph₂] [DecidableEq Z₂] [DecidableEq RuleIdx₂]
    {r : ℕ} (hr : 0 < r)
    (W₁ : WeightedRewriteSystem K Alph₁ Z₁ RuleIdx₁ r)
    (W₂ : WeightedRewriteSystem K Alph₂ Z₂ RuleIdx₂ r)
    (hout₁ : W₁.outdegLeOne) (hout₂ : W₂.outdegLeOne) :
    IsFinitelyPresentedAlg K (W₁.disjointUnion W₂).subalgebra ↔
      IsFinitelyPresentedAlg K W₁.subalgebra ∧
      IsFinitelyPresentedAlg K W₂.subalgebra := by
  have hout := disjointUnion_outdegLeOne W₁ W₂ hout₁ hout₂
  rw [weighted_fp_iff_finite_nonzero_cycles hr (W₁.disjointUnion W₂) hout,
    weighted_fp_iff_finite_nonzero_cycles hr W₁ hout₁,
    weighted_fp_iff_finite_nonzero_cycles hr W₂ hout₂]
  let S := { c : List (List (Alph₁ ⊕ Alph₂) × (RuleIdx₁ ⊕ RuleIdx₂) × List (Alph₁ ⊕ Alph₂)) |
    (W₁.disjointUnion W₂).IsCoreCycle c ∧
    (1 - (W₁.disjointUnion W₂).cycleProduct (c.map fun e => e.2.1)).det = 0 }
  let S₁ := { c₁ : List (List Alph₁ × RuleIdx₁ × List Alph₁) |
    W₁.IsCoreCycle c₁ ∧ (1 - W₁.cycleProduct (c₁.map fun e => e.2.1)).det = 0 }
  let S₂ := { c₂ : List (List Alph₂ × RuleIdx₂ × List Alph₂) |
    W₂.IsCoreCycle c₂ ∧ (1 - W₂.cycleProduct (c₂.map fun e => e.2.1)).det = 0 }
  have hS_eq : S = (List.map (inlEdge (Alph₂ := Alph₂) (RuleIdx₂ := RuleIdx₂)) '' S₁) ∪
      (List.map (inrEdge (Alph₁ := Alph₁) (RuleIdx₁ := RuleIdx₁)) '' S₂) := by
    ext c
    simp only [S, S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hc, hdet⟩
      rcases (disjointUnion_isCoreCycle_iff W₁ W₂ c).mp hc with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
      · left
        refine ⟨c₁, ⟨hc₁, ?_⟩, rfl⟩
        rwa [disjointUnion_cycleProduct_inl] at hdet
      · right
        refine ⟨c₂, ⟨hc₂, ?_⟩, rfl⟩
        rwa [disjointUnion_cycleProduct_inr] at hdet
    · rintro (⟨c₁, ⟨hc₁, hdet⟩, rfl⟩ | ⟨c₂, ⟨hc₂, hdet⟩, rfl⟩)
      · refine ⟨(disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inl ⟨c₁, hc₁, rfl⟩), ?_⟩
        rwa [disjointUnion_cycleProduct_inl]
      · refine ⟨(disjointUnion_isCoreCycle_iff W₁ W₂ _).mpr (Or.inr ⟨c₂, hc₂, rfl⟩), ?_⟩
        rwa [disjointUnion_cycleProduct_inr]
  change S.Finite ↔ S₁.Finite ∧ S₂.Finite
  rw [hS_eq, Set.finite_union,
    Set.finite_image_iff (List.map_injective_iff.mpr inlEdge_injective).injOn,
    Set.finite_image_iff (List.map_injective_iff.mpr inrEdge_injective).injOn]

end DisjointUnion

end DecidingAbstractFreenessFull
