module

public import DecidingAbstractFreenessFull.Definitions
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreenessFull

/-! ### 1. Monomial / Word Support, `polyDeg`, and Leading Homogeneous Part -/

section MonomialSupport
open scoped Classical

noncomputable abbrev toMA {K A : Type*} [CommSemiring K] :
    FreeAlgebra K A ≃ₐ[K] MonoidAlgebra K (FreeMonoid A) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

lemma evalWord_nil {K A : Type*} [CommSemiring K] :
    evalWord (K := K) (A := A) [] = 1 := by
  simp [evalWord]

lemma evalWord_singleton {K A : Type*} [CommSemiring K] (a : A) :
    evalWord (K := K) [a] = FreeAlgebra.ι K a := by
  simp [evalWord]

lemma evalWord_cons {K A : Type*} [CommSemiring K] (a : A) (w : List A) :
    evalWord (K := K) (a :: w) = FreeAlgebra.ι K a * evalWord w := by
  simp [evalWord]

lemma evalWord_append {K A : Type*} [CommSemiring K] (u v : List A) :
    evalWord (K := K) (u ++ v) = evalWord u * evalWord v := by
  simp [evalWord, List.prod_append]

lemma toMA_ι {K A : Type*} [CommSemiring K] (a : A) :
    toMA (FreeAlgebra.ι K a) = MonoidAlgebra.single (FreeMonoid.of a) (1 : K) := by
  simp [toMA, FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]

lemma toMA_algebraMap {K A : Type*} [CommSemiring K] (c : K) :
    toMA (algebraMap K (FreeAlgebra K A) c) = MonoidAlgebra.single (1 : FreeMonoid A) c := by
  rw [AlgEquiv.commutes]
  rfl

lemma toMA_evalWord {K A : Type*} [CommSemiring K] (w : List A) :
    toMA (evalWord (K := K) w) = MonoidAlgebra.single (FreeMonoid.ofList w) (1 : K) := by
  induction w with
  | nil =>
    simp only [evalWord_nil, map_one, FreeMonoid.ofList_nil]
    rfl
  | cons a w ih =>
    rw [evalWord_cons, map_mul, toMA_ι, ih, MonoidAlgebra.single_mul_single, one_mul,
      FreeMonoid.ofList_cons]

lemma toMA_symm_single {K A : Type*} [CommSemiring K] (w : FreeMonoid A) (c : K) :
    toMA.symm (MonoidAlgebra.single w c) = c • evalWord (FreeMonoid.toList w) := by
  apply toMA.injective
  rw [AlgEquiv.apply_symm_apply, map_smul, toMA_evalWord, FreeMonoid.ofList_toList,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

noncomputable def coeff {K A : Type*} [CommSemiring K] (w : List A) (f : FreeAlgebra K A) : K :=
  (toMA f).coeff (FreeMonoid.ofList w)

lemma coeff_zero {K A : Type*} [CommSemiring K] (w : List A) :
    coeff w (0 : FreeAlgebra K A) = 0 := by
  simp [coeff]

lemma coeff_one {K A : Type*} [CommSemiring K] (w : List A) :
    coeff w (1 : FreeAlgebra K A) = if w = [] then 1 else 0 := by
  rw [coeff, map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : w = []
  · subst hw; simp
  · rw [ite_eq_right hw, ite_eq_right]
    intro h
    exact hw (congrArg FreeMonoid.toList h)

lemma coeff_algebraMap {K A : Type*} [CommSemiring K] (w : List A) (c : K) :
    coeff w (algebraMap K (FreeAlgebra K A) c) = if w = [] then c else 0 := by
  rw [coeff, toMA_algebraMap, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : w = []
  · subst hw; simp
  · rw [ite_eq_right hw, ite_eq_right]
    intro h
    exact hw (congrArg FreeMonoid.toList h)

lemma coeff_ι {K A : Type*} [CommSemiring K] (w : List A) (a : A) :
    coeff w (FreeAlgebra.ι K a) = if w = [a] then 1 else 0 := by
  rw [coeff, toMA_ι, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : w = [a]
  · subst hw; simp
  · rw [ite_eq_right hw, ite_eq_right]
    intro h
    exact hw (congrArg FreeMonoid.toList h)

lemma coeff_evalWord {K A : Type*} [CommSemiring K] (w u : List A) :
    coeff w (evalWord (K := K) u) = if u = w then 1 else 0 := by
  rw [coeff, toMA_evalWord, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : u = w
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro heq
    exact h (congrArg FreeMonoid.toList heq.symm)

lemma coeff_evalWord_self {K A : Type*} [CommSemiring K] (w : List A) :
    coeff w (evalWord (K := K) w) = 1 := by
  simp [coeff_evalWord]

lemma coeff_add {K A : Type*} [CommSemiring K] (w : List A) (f g : FreeAlgebra K A) :
    coeff w (f + g) = coeff w f + coeff w g := by
  simp [coeff]

lemma coeff_neg {K A : Type*} [CommRing K] (w : List A) (f : FreeAlgebra K A) :
    coeff w (-f) = -coeff w f := by
  simp [coeff]

lemma coeff_sub {K A : Type*} [CommRing K] (w : List A) (f g : FreeAlgebra K A) :
    coeff w (f - g) = coeff w f - coeff w g := by
  simp [coeff]

lemma coeff_smul {K A : Type*} [CommSemiring K] (w : List A) (c : K) (f : FreeAlgebra K A) :
    coeff w (c • f) = c * coeff w f := by
  simp [coeff]

lemma coeff_sum {K A ι : Type*} [CommSemiring K] (w : List A) (s : Finset ι)
    (g : ι → FreeAlgebra K A) :
    coeff w (∑ i ∈ s, g i) = ∑ i ∈ s, coeff w (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | @insert i s hi ih => simp [Finset.sum_insert hi, coeff_add, ih]

lemma ext_coeff {K A : Type*} [CommSemiring K] {f g : FreeAlgebra K A}
    (h : ∀ w : List A, coeff w f = coeff w g) : f = g := by
  apply toMA.injective
  ext w
  simpa [coeff] using h (FreeMonoid.toList w)

lemma sum_coeff_evalWord {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) :
    ∑ w ∈ (toMA f).coeff.support, (toMA f).coeff w • evalWord (FreeMonoid.toList w) = f := by
  apply toMA.injective
  rw [map_sum]
  simp_rw [map_smul, toMA_evalWord, FreeMonoid.ofList_toList, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_sum]
  exact Finsupp.sum_single (toMA f).coeff

lemma coeff_mul {K A : Type*} [CommSemiring K] (w : List A) (f g : FreeAlgebra K A) :
    coeff w (f * g) =
      ∑ i ∈ Finset.range (w.length + 1), coeff (w.take i) f * coeff (w.drop i) g := by
  conv_lhs => rw [← sum_coeff_evalWord f, ← sum_coeff_evalWord g]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← evalWord_append, coeff_sum, coeff_smul,
    coeff_evalWord, mul_ite, mul_one, mul_zero]
  have hL : ∀ x ∈ (toMA f).coeff.support, ∀ y ∈ (toMA g).coeff.support,
      (if FreeMonoid.toList x ++ FreeMonoid.toList y = w then
        (toMA f).coeff x * (toMA g).coeff y else 0) =
      ∑ i ∈ Finset.range (w.length + 1),
        (if FreeMonoid.toList x = w.take i then (toMA f).coeff x else 0) *
        (if FreeMonoid.toList y = w.drop i then (toMA g).coeff y else 0) := by
    intro x _ y _
    by_cases hxy : FreeMonoid.toList x ++ FreeMonoid.toList y = w
    · rw [ite_eq_left hxy]
      have hlen : (FreeMonoid.toList x).length ≤ w.length := by
        rw [← hxy, List.length_append]
        exact Nat.le_add_right _ _
      have hmem : (FreeMonoid.toList x).length ∈ Finset.range (w.length + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)
      symm
      rw [Finset.sum_eq_single (FreeMonoid.toList x).length]
      · have ht : w.take (FreeMonoid.toList x).length = FreeMonoid.toList x := by
          rw [← hxy, List.take_left]
        have hd : w.drop (FreeMonoid.toList x).length = FreeMonoid.toList y := by
          rw [← hxy, List.drop_left]
        rw [ite_eq_left ht.symm, ite_eq_left hd.symm]
      · intro i hi hne
        by_cases htx : FreeMonoid.toList x = w.take i
        · exfalso
          have hli : (FreeMonoid.toList x).length = (w.take i).length := congrArg List.length htx
          rw [List.length_take, min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at hli
          exact hne hli.symm
        · simp [htx]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hxy]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases htx : FreeMonoid.toList x = w.take i
      · rw [ite_eq_left htx, ite_eq_right]
        · simp
        · intro hdy
          apply hxy
          rw [htx, hdy, List.take_append_drop]
      · simp [htx]
  calc
    ∑ x ∈ (toMA f).coeff.support, ∑ y ∈ (toMA g).coeff.support,
        (if FreeMonoid.toList x ++ FreeMonoid.toList y = w then
          (toMA f).coeff x * (toMA g).coeff y else 0)
      = ∑ x ∈ (toMA f).coeff.support, ∑ y ∈ (toMA g).coeff.support,
          ∑ i ∈ Finset.range (w.length + 1),
            (if FreeMonoid.toList x = w.take i then (toMA f).coeff x else 0) *
            (if FreeMonoid.toList y = w.drop i then (toMA g).coeff y else 0) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hL x hx y hy
    _ = ∑ i ∈ Finset.range (w.length + 1),
          (∑ x ∈ (toMA f).coeff.support,
            if FreeMonoid.toList x = w.take i then (toMA f).coeff x else 0) *
          (∑ y ∈ (toMA g).coeff.support,
            if FreeMonoid.toList y = w.drop i then (toMA g).coeff y else 0) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.sum_comm (s := (toMA g).coeff.support) (t := Finset.range (w.length + 1))]
          rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (w.length + 1), coeff (w.take i) f * coeff (w.drop i) g := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          · conv_rhs => rw [← sum_coeff_evalWord f, coeff_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [coeff_smul, coeff_evalWord, mul_ite, mul_one, mul_zero]
          · conv_rhs => rw [← sum_coeff_evalWord g, coeff_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [coeff_smul, coeff_evalWord, mul_ite, mul_one, mul_zero]

end MonomialSupport

/-! ### 2. `polyDeg` and `leadingHomog` -/

section PolyDegAndHomog
open scoped Classical

lemma mem_support_toMA_iff {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A)
    (w : FreeMonoid A) :
    w ∈ (toMA f).coeff.support ↔ coeff (FreeMonoid.toList w) f ≠ 0 := by
  simp [coeff, Finsupp.mem_support_iff]

lemma polyDeg_le_iff {K A : Type*} [CommSemiring K] {f : FreeAlgebra K A} {d : ℕ} :
    polyDeg f ≤ d ↔ ∀ w : List A, d < w.length → coeff w f = 0 := by
  unfold polyDeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h w hw
    by_contra hne
    have hmem : FreeMonoid.ofList w ∈ (toMA f).coeff.support :=
      Finsupp.mem_support_iff.mpr hne
    have hle := h (FreeMonoid.ofList w) hmem
    exact Nat.not_le.mpr hw hle
  · intro h w hw
    by_contra hlt
    have hlt' : d < (FreeMonoid.toList w).length := Nat.lt_of_not_ge hlt
    exact (Finsupp.mem_support_iff.mp hw) (h (FreeMonoid.toList w) hlt')

lemma coeff_eq_zero_of_polyDeg_lt {K A : Type*} [CommSemiring K] {f : FreeAlgebra K A}
    {w : List A} (hw : polyDeg f < w.length) : coeff w f = 0 :=
  polyDeg_le_iff.mp le_rfl w hw

lemma exists_word_length_eq_polyDeg {K A : Type*} [CommSemiring K] {f : FreeAlgebra K A}
    (hf : f ≠ 0) : ∃ w : List A, w.length = polyDeg f ∧ coeff w f ≠ 0 := by
  have hne : (toMA f).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hf
    apply toMA.injective
    apply MonoidAlgebra.coeff_injective
    simpa using h0
  obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup _ hne
    (fun w : FreeMonoid A => (FreeMonoid.toList w).length)
  refine ⟨FreeMonoid.toList w, ?_, ?_⟩
  · simpa [polyDeg] using hmax.symm
  · simpa [coeff] using Finsupp.mem_support_iff.mp hw

@[simp]
lemma polyDeg_zero {K A : Type*} [CommSemiring K] :
    polyDeg (0 : FreeAlgebra K A) = 0 := by
  simp [polyDeg]

@[simp]
lemma polyDeg_one {K A : Type*} [CommSemiring K] :
    polyDeg (1 : FreeAlgebra K A) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_one, ite_eq_right]
  intro h; subst h; simp at hw

@[simp]
lemma polyDeg_algebraMap {K A : Type*} [CommSemiring K] (c : K) :
    polyDeg (algebraMap K (FreeAlgebra K A) c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_algebraMap, ite_eq_right]
  intro h; subst h; simp at hw

lemma polyDeg_ι_le {K A : Type*} [CommSemiring K] (a : A) :
    polyDeg (FreeAlgebra.ι K a) ≤ 1 := by
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_ι, ite_eq_right]
  intro h; subst h; simp at hw

lemma polyDeg_ι {K A : Type*} [CommSemiring K] [Nontrivial K] (a : A) :
    polyDeg (FreeAlgebra.ι K a) = 1 := by
  apply le_antisymm (polyDeg_ι_le a)
  have hmem : FreeMonoid.of a ∈ (toMA (FreeAlgebra.ι K a)).coeff.support := by
    rw [toMA_ι, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_left rfl]
    exact one_ne_zero
  exact Finset.le_sup (f := fun w : FreeMonoid A => (FreeMonoid.toList w).length) hmem

lemma polyDeg_evalWord_le {K A : Type*} [CommSemiring K] (w : List A) :
    polyDeg (evalWord (K := K) w) ≤ w.length := by
  rw [polyDeg_le_iff]
  intro u hu
  rw [coeff_evalWord, ite_eq_right]
  intro h; subst h; exact Nat.lt_irrefl _ hu

lemma polyDeg_evalWord {K A : Type*} [CommSemiring K] [Nontrivial K] (w : List A) :
    polyDeg (evalWord (K := K) w) = w.length := by
  apply le_antisymm (polyDeg_evalWord_le w)
  have hmem : FreeMonoid.ofList w ∈ (toMA (evalWord (K := K) w)).coeff.support := by
    rw [toMA_evalWord, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_left rfl]
    exact one_ne_zero
  exact Finset.le_sup (f := fun u : FreeMonoid A => (FreeMonoid.toList u).length) hmem

lemma polyDeg_add_le {K A : Type*} [CommSemiring K] (f g : FreeAlgebra K A) :
    polyDeg (f + g) ≤ max (polyDeg f) (polyDeg g) := by
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_add,
    coeff_eq_zero_of_polyDeg_lt (lt_of_le_of_lt (le_max_left _ _) hw),
    coeff_eq_zero_of_polyDeg_lt (lt_of_le_of_lt (le_max_right _ _) hw),
    add_zero]

lemma polyDeg_sum_le {K A ι : Type*} [CommSemiring K] (s : Finset ι)
    (g : ι → FreeAlgebra K A) (d : ℕ) (h : ∀ i ∈ s, polyDeg (g i) ≤ d) :
    polyDeg (∑ i ∈ s, g i) ≤ d := by
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi =>
    coeff_eq_zero_of_polyDeg_lt (lt_of_le_of_lt (h i hi) hw)

@[simp]
lemma polyDeg_neg {K A : Type*} [CommRing K] (f : FreeAlgebra K A) :
    polyDeg (-f) = polyDeg f := by
  apply le_antisymm
  · rw [polyDeg_le_iff]
    intro w hw
    rw [coeff_neg, coeff_eq_zero_of_polyDeg_lt hw, neg_zero]
  · rw [polyDeg_le_iff]
    intro w hw
    have := coeff_eq_zero_of_polyDeg_lt (f := -f) hw
    simpa [coeff_neg] using this

lemma polyDeg_sub_le {K A : Type*} [CommRing K] (f g : FreeAlgebra K A) :
    polyDeg (f - g) ≤ max (polyDeg f) (polyDeg g) := by
  rw [sub_eq_add_neg]
  simpa [polyDeg_neg] using polyDeg_add_le f (-g)

lemma polyDeg_smul_le {K A : Type*} [CommSemiring K] (c : K) (f : FreeAlgebra K A) :
    polyDeg (c • f) ≤ polyDeg f := by
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_smul, coeff_eq_zero_of_polyDeg_lt hw, mul_zero]

lemma polyDeg_mul_le {K A : Type*} [CommSemiring K] (f g : FreeAlgebra K A) :
    polyDeg (f * g) ≤ polyDeg f + polyDeg g := by
  rw [polyDeg_le_iff]
  intro w hw
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : polyDeg f < i
  · have hlen : polyDeg f < (w.take i).length := by
      rw [List.length_take, min_eq_left hi_le]
      exact h1
    rw [coeff_eq_zero_of_polyDeg_lt hlen, zero_mul]
  · have hi_le_f : i ≤ polyDeg f := Nat.le_of_not_lt h1
    have hlen : polyDeg g < (w.drop i).length := by
      rw [List.length_drop]
      omega
    rw [coeff_eq_zero_of_polyDeg_lt hlen, mul_zero]

lemma polyDeg_eq_zero_iff_mem_range_algebraMap {K A : Type*} [CommSemiring K]
    (f : FreeAlgebra K A) :
    polyDeg f = 0 ↔ f ∈ Set.range (algebraMap K (FreeAlgebra K A)) := by
  constructor
  · intro h
    refine ⟨coeff [] f, ?_⟩
    apply ext_coeff
    intro w
    rw [coeff_algebraMap]
    cases w with
    | nil => simp
    | cons a w =>
      rw [ite_eq_right (List.cons_ne_nil _ _)]
      exact (coeff_eq_zero_of_polyDeg_lt (by simp [h])).symm
  · rintro ⟨c, rfl⟩
    exact polyDeg_algebraMap c

lemma polyDeg_mul {K A : Type*} [CommSemiring K] [NoZeroDivisors K]
    {f g : FreeAlgebra K A} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyDeg (f * g) = polyDeg f + polyDeg g := by
  apply le_antisymm (polyDeg_mul_le f g)
  obtain ⟨w₁, hw₁_len, hw₁_ne⟩ := exists_word_length_eq_polyDeg hf
  obtain ⟨w₂, hw₂_len, hw₂_ne⟩ := exists_word_length_eq_polyDeg hg
  have hcoeff : coeff (w₁ ++ w₂) (f * g) = coeff w₁ f * coeff w₂ g := by
    rw [coeff_mul, Finset.sum_eq_single w₁.length]
    · simp
    · intro i hi hne
      have hi_le : i ≤ (w₁ ++ w₂).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlen : polyDeg g < ((w₁ ++ w₂).drop i).length := by
          rw [List.length_drop, List.length_append, hw₁_len, hw₂_len]
          omega
        rw [coeff_eq_zero_of_polyDeg_lt hlen, mul_zero]
      · have hlen : polyDeg f < ((w₁ ++ w₂).take i).length := by
          rw [List.length_take, min_eq_left hi_le]
          omega
        rw [coeff_eq_zero_of_polyDeg_lt hlen, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range, List.length_append]
      omega
  have hne : coeff (w₁ ++ w₂) (f * g) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hw₁_ne hw₂_ne
  have hmem : FreeMonoid.ofList (w₁ ++ w₂) ∈ (toMA (f * g)).coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  have hle := Finset.le_sup (f := fun w : FreeMonoid A => (FreeMonoid.toList w).length) hmem
  change (w₁ ++ w₂).length ≤ polyDeg (f * g) at hle
  rwa [List.length_append, hw₁_len, hw₂_len] at hle

noncomputable def homogPart {K A : Type*} [CommSemiring K] (d : ℕ)
    (f : FreeAlgebra K A) : FreeAlgebra K A :=
  ∑ w ∈ (toMA f).coeff.support.filter (fun w : FreeMonoid A => (FreeMonoid.toList w).length = d),
    (toMA f).coeff w • evalWord (FreeMonoid.toList w)

lemma coeff_homogPart {K A : Type*} [CommSemiring K] (d : ℕ) (f : FreeAlgebra K A)
    (u : List A) :
    coeff u (homogPart d f) = if u.length = d then coeff u f else 0 := by
  unfold homogPart
  rw [coeff_sum]
  simp_rw [coeff_smul, coeff_evalWord, mul_ite, mul_one, mul_zero]
  by_cases hu : u.length = d
  · rw [ite_eq_left hu]
    by_cases hmem : FreeMonoid.ofList u ∈ (toMA f).coeff.support
    · have hfmem : FreeMonoid.ofList u ∈
          (toMA f).coeff.support.filter (fun w : FreeMonoid A => (FreeMonoid.toList w).length = d) :=
        Finset.mem_filter.mpr ⟨hmem, by simpa using hu⟩
      rw [Finset.sum_eq_single (FreeMonoid.ofList u)]
      · simp [coeff]
      · intro w _ hne
        rw [ite_eq_right]
        intro h
        exact hne (FreeMonoid.toListEquiv.injective h)
      · intro hnot; exact absurd hfmem hnot
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro w hw
        rw [ite_eq_right]
        intro h
        apply hmem
        have : w = FreeMonoid.ofList u := FreeMonoid.toListEquiv.injective h
        subst this
        exact (Finset.mem_filter.mp hw).1
  · rw [ite_eq_right hu]
    apply Finset.sum_eq_zero
    intro w hw
    rw [ite_eq_right]
    intro h
    apply hu
    have hlen := (Finset.mem_filter.mp hw).2
    rwa [← h]

lemma homogPart_zero {K A : Type*} [CommSemiring K] (d : ℕ) :
    homogPart d (0 : FreeAlgebra K A) = 0 := by
  apply ext_coeff
  intro u
  simp [coeff_homogPart, coeff_zero]

lemma homogPart_add {K A : Type*} [CommSemiring K] (d : ℕ) (f g : FreeAlgebra K A) :
    homogPart d (f + g) = homogPart d f + homogPart d g := by
  apply ext_coeff
  intro u
  simp only [coeff_add, coeff_homogPart]
  split_ifs <;> simp

lemma homogPart_neg {K A : Type*} [CommRing K] (d : ℕ) (f : FreeAlgebra K A) :
    homogPart d (-f) = -homogPart d f := by
  apply ext_coeff
  intro u
  simp only [coeff_neg, coeff_homogPart]
  split_ifs <;> simp

lemma homogPart_sub {K A : Type*} [CommRing K] (d : ℕ) (f g : FreeAlgebra K A) :
    homogPart d (f - g) = homogPart d f - homogPart d g := by
  rw [sub_eq_add_neg, homogPart_add, homogPart_neg, ← sub_eq_add_neg]

lemma homogPart_smul {K A : Type*} [CommSemiring K] (d : ℕ) (c : K) (f : FreeAlgebra K A) :
    homogPart d (c • f) = c • homogPart d f := by
  apply ext_coeff
  intro u
  simp only [coeff_smul, coeff_homogPart]
  split_ifs <;> simp

lemma homogPart_sum {K A ι : Type*} [CommSemiring K] (d : ℕ) (s : Finset ι)
    (g : ι → FreeAlgebra K A) :
    homogPart d (∑ i ∈ s, g i) = ∑ i ∈ s, homogPart d (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [homogPart_zero]
  | @insert i s hi ih => simp [Finset.sum_insert hi, homogPart_add, ih]

lemma isHomogeneous_homogPart {K A : Type*} [CommSemiring K] (d : ℕ) (f : FreeAlgebra K A) :
    IsHomogeneous (homogPart d f) := by
  refine ⟨d, fun w hw => ?_⟩
  rw [mem_support_toMA_iff, coeff_homogPart] at hw
  by_cases h : (FreeMonoid.toList w).length = d
  · exact h
  · exfalso; exact hw (ite_eq_right h)

lemma isHomogeneous_iff_coeff {K A : Type*} [CommSemiring K] {f : FreeAlgebra K A} :
    IsHomogeneous f ↔ ∃ d : ℕ, ∀ w : List A, coeff w f ≠ 0 → w.length = d := by
  simp only [IsHomogeneous, mem_support_toMA_iff]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun w hw => hd (FreeMonoid.ofList w) hw⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, fun w hw => hd (FreeMonoid.toList w) hw⟩

lemma homogPart_eq_self_of_forall_len {K A : Type*} [CommSemiring K] {d : ℕ}
    {f : FreeAlgebra K A} (h : ∀ w : List A, coeff w f ≠ 0 → w.length = d) :
    homogPart d f = f := by
  apply ext_coeff
  intro u
  rw [coeff_homogPart]
  split_ifs with hu
  · rfl
  · by_contra hne
    exact hu (h u (Ne.symm hne))

lemma homogPart_eq_zero_of_lt {K A : Type*} [CommSemiring K] {f : FreeAlgebra K A} {d : ℕ}
    (hd : polyDeg f < d) : homogPart d f = 0 := by
  apply ext_coeff
  intro u
  rw [coeff_homogPart, coeff_zero]
  split_ifs with hu
  · exact coeff_eq_zero_of_polyDeg_lt (hu ▸ hd)
  · rfl

lemma sum_homogPart {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) :
    ∑ d ∈ Finset.range (polyDeg f + 1), homogPart d f = f := by
  apply ext_coeff
  intro u
  rw [coeff_sum]
  by_cases hu : u.length ≤ polyDeg f
  · rw [Finset.sum_eq_single u.length]
    · simp [coeff_homogPart]
    · intro d _ hne
      simp [coeff_homogPart, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)) hnot
  · have hgt : polyDeg f < u.length := Nat.lt_of_not_ge hu
    rw [coeff_eq_zero_of_polyDeg_lt hgt]
    apply Finset.sum_eq_zero
    intro d hd
    rw [coeff_homogPart, ite_eq_right]
    intro heq
    have := Finset.mem_range.mp hd
    omega

noncomputable def leadingHomog {K A : Type*} [CommSemiring K]
    (f : FreeAlgebra K A) : FreeAlgebra K A :=
  homogPart (polyDeg f) f

lemma coeff_leadingHomog {K A : Type*} [CommSemiring K] (w : List A) (f : FreeAlgebra K A) :
    coeff w (leadingHomog f) = if w.length = polyDeg f then coeff w f else 0 :=
  coeff_homogPart (polyDeg f) f w

@[simp]
lemma leadingHomog_zero {K A : Type*} [CommSemiring K] :
    leadingHomog (0 : FreeAlgebra K A) = 0 := by
  simp [leadingHomog, homogPart_zero]

lemma leadingHomog_ne_zero {K A : Type*} [CommSemiring K] {f : FreeAlgebra K A}
    (hf : f ≠ 0) : leadingHomog f ≠ 0 := by
  obtain ⟨w, hw_len, hw_ne⟩ := exists_word_length_eq_polyDeg hf
  intro h0
  have := congrArg (coeff w) h0
  rw [coeff_leadingHomog, ite_eq_left hw_len, coeff_zero] at this
  exact hw_ne this

lemma leadingHomog_mul {K A : Type*} [CommSemiring K] [NoZeroDivisors K]
    {f g : FreeAlgebra K A} (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingHomog (f * g) = leadingHomog f * leadingHomog g := by
  apply ext_coeff
  intro w
  rw [coeff_leadingHomog, polyDeg_mul hf hg]
  by_cases hw : w.length = polyDeg f + polyDeg g
  · rw [ite_eq_left hw, coeff_mul, coeff_mul, Finset.sum_congr rfl]
    intro i hi
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_leadingHomog, coeff_leadingHomog]
    by_cases hif : i = polyDeg f
    · have hl1 : (w.take i).length = polyDeg f := by
        rw [List.length_take, min_eq_left hi_le, hif]
      have hl2 : (w.drop i).length = polyDeg g := by
        rw [List.length_drop, hw, hif]
        omega
      rw [ite_eq_left hl1, ite_eq_left hl2]
    · rcases lt_or_gt_of_ne hif with hlt | hgt
      · have hlen : polyDeg g < (w.drop i).length := by
          rw [List.length_drop, hw]
          omega
        rw [coeff_eq_zero_of_polyDeg_lt hlen, mul_zero]
        have hl1 : (w.take i).length ≠ polyDeg f := by
          rw [List.length_take, min_eq_left hi_le]
          exact ne_of_lt hlt
        rw [ite_eq_right hl1, zero_mul]
      · have hlen : polyDeg f < (w.take i).length := by
          rw [List.length_take, min_eq_left hi_le]
          exact hgt
        rw [coeff_eq_zero_of_polyDeg_lt hlen, zero_mul]
        have hl1 : (w.take i).length ≠ polyDeg f := by
          rw [List.length_take, min_eq_left hi_le]
          exact ne_of_gt hgt
        rw [ite_eq_right hl1, zero_mul]
  · rw [ite_eq_right hw, coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_leadingHomog, coeff_leadingHomog]
    split_ifs with h1 h2
    · exfalso
      apply hw
      have hlen_sum : (w.take i).length + (w.drop i).length = w.length := by
        rw [← List.length_append, List.take_append_drop]
      rw [← hlen_sum, h1, h2]
    · simp
    · simp
    · simp

lemma polyDeg_sub_leadingHomog_lt {K A : Type*} [CommRing K] {f : FreeAlgebra K A}
    (hf : 0 < polyDeg f) : polyDeg (f - leadingHomog f) < polyDeg f := by
  refine Nat.lt_of_le_pred hf ?_
  rw [polyDeg_le_iff, Nat.pred_eq_sub_one]
  intro w hw
  rw [coeff_sub, coeff_leadingHomog]
  by_cases hlt : polyDeg f < w.length
  · have := coeff_eq_zero_of_polyDeg_lt hlt
    rw [this, ite_eq_right (ne_of_gt hlt), sub_zero]
  · have heq : w.length = polyDeg f := by omega
    rw [ite_eq_left heq, sub_self]

lemma sub_leadingHomog_eq_zero_of_polyDeg_eq_zero {K A : Type*} [CommRing K]
    {f : FreeAlgebra K A} (hf : polyDeg f = 0) : f - leadingHomog f = 0 := by
  apply ext_coeff
  intro w
  rw [coeff_sub, coeff_leadingHomog, hf, coeff_zero]
  cases w with
  | nil => simp
  | cons a w =>
    have hc : coeff (a :: w) f = 0 := coeff_eq_zero_of_polyDeg_lt (by simp [hf])
    simp [hc]

lemma polyDeg_evalRawPoly_le {K A : Type*} [CommSemiring K] (p : RawPoly A K) (d : ℕ)
    (hp : ∀ t ∈ p, t.1.length ≤ d) : polyDeg (evalRawPoly (K := K) p) ≤ d := by
  unfold evalRawPoly
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (polyDeg_add_le _ _).trans (max_le ?_ (ih fun s hs => hp s (List.mem_cons_of_mem t hs)))
    refine (polyDeg_smul_le _ _).trans ?_
    exact (polyDeg_evalWord_le t.1).trans (hp t List.mem_cons_self)

lemma polyDeg_evalRawPolyFin_le {K : Type*} [CommSemiring K] (n : ℕ) (p : RawPoly ℕ K) (d : ℕ)
    (hp : ∀ t ∈ p, t.1.length ≤ d) : polyDeg (evalRawPolyFin (K := K) n p) ≤ d := by
  unfold evalRawPolyFin
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (polyDeg_add_le _ _).trans (max_le ?_ (ih fun s hs => hp s (List.mem_cons_of_mem t hs)))
    refine (polyDeg_smul_le _ _).trans ?_
    have hword : ∀ w : List ℕ,
        polyDeg (liftWordFin (K := K) n w) ≤ w.length := by
      intro w
      induction w with
      | nil => simp [liftWordFin]
      | cons a w ihw =>
        simp only [liftWordFin, List.map_cons, List.prod_cons, List.length_cons]
        refine (polyDeg_mul_le _ _).trans ?_
        have ha : polyDeg (if h : a < n then FreeAlgebra.ι K (⟨a, h⟩ : Fin n) else 0) ≤ 1 := by
          by_cases h : a < n
          · rw [dite_eq_left h]; exact polyDeg_ι_le _
          · rw [dite_eq_right h]; simp
        change polyDeg (if h : a < n then FreeAlgebra.ι K (⟨a, h⟩ : Fin n) else 0) +
          polyDeg (liftWordFin (K := K) n w) ≤ w.length + 1
        omega
    exact (hword t.1).trans (hp t List.mem_cons_self)

end PolyDegAndHomog

/-! ### 3. Units, Coefficient Automorphisms, and Exact BPR Question 9 Equivalences -/

section UnitsAndBPR
open scoped Classical

lemma isUnit_iff_mem_range_algebraMap_ne_zero {K A : Type*} [Field K]
    (u : FreeAlgebra K A) :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (FreeAlgebra K A) c := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at huv; exact zero_ne_one huv
    have hv0 : v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at huv; exact zero_ne_one huv
    have hdeg : polyDeg u + polyDeg v = 0 := by
      rw [← polyDeg_mul hu0 hv0, huv, polyDeg_one]
    have hdu : polyDeg u = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
    obtain ⟨c, hc⟩ := (polyDeg_eq_zero_iff_mem_range_algebraMap u).mp hdu
    refine ⟨c, ?_, hc.symm⟩
    intro hc0
    apply hu0
    rw [← hc, hc0, map_zero]
  · rintro ⟨c, hc, rfl⟩
    exact IsUnit.map (algebraMap K (FreeAlgebra K A)) (Ne.isUnit hc)

lemma isUnit_subalgebra_iff_mem_range_algebraMap_ne_zero {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (u : R) :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K R c := by
  constructor
  · intro hu
    have huA : IsUnit (u : FreeAlgebra K A) := hu.map R.val.toRingHom
    obtain ⟨c, hc, heq⟩ := (isUnit_iff_mem_range_algebraMap_ne_zero (u : FreeAlgebra K A)).mp huA
    refine ⟨c, hc, Subtype.ext heq⟩
  · rintro ⟨c, hc, rfl⟩
    exact IsUnit.map (algebraMap K R) (Ne.isUnit hc)

noncomputable def mapCoeffRingEquiv {K B : Type*} [CommSemiring K] (σ : K ≃+* K) :
    FreeAlgebra K B ≃+* FreeAlgebra K B :=
  toMA.toRingEquiv.trans ((MonoidAlgebra.mapRingEquiv (FreeMonoid B) σ).trans toMA.symm.toRingEquiv)

lemma mapCoeffRingEquiv_ι {K B : Type*} [CommSemiring K] (σ : K ≃+* K) (b : B) :
    mapCoeffRingEquiv σ (FreeAlgebra.ι K b) = FreeAlgebra.ι K b := by
  apply toMA.injective
  simp [mapCoeffRingEquiv, toMA_ι]

lemma mapCoeffRingEquiv_algebraMap {K B : Type*} [CommSemiring K] (σ : K ≃+* K) (k : K) :
    mapCoeffRingEquiv σ (algebraMap K (FreeAlgebra K B) k) =
      algebraMap K (FreeAlgebra K B) (σ k) := by
  apply toMA.injective
  simp [mapCoeffRingEquiv]

lemma mapCoeffRingEquiv_smul {K B : Type*} [CommSemiring K] (σ : K ≃+* K) (k : K)
    (f : FreeAlgebra K B) :
    mapCoeffRingEquiv σ (k • f) = σ k • mapCoeffRingEquiv σ f := by
  rw [Algebra.smul_def, map_mul, mapCoeffRingEquiv_algebraMap, Algebra.smul_def]

noncomputable def augHom (K A : Type*) [CommSemiring K] : FreeAlgebra K A →ₐ[K] K :=
  FreeAlgebra.algebraMapInv

@[simp]
lemma augHom_ι {K A : Type*} [CommSemiring K] (a : A) :
    augHom K A (FreeAlgebra.ι K a) = 0 := by
  simp [augHom, FreeAlgebra.algebraMapInv]

@[simp]
lemma augHom_algebraMap {K A : Type*} [CommSemiring K] (c : K) :
    augHom K A (algebraMap K (FreeAlgebra K A) c) = c := by
  simp [augHom, FreeAlgebra.algebraMap_leftInverse c]

lemma augHom_eq_coeff_nil {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) :
    augHom K A f = coeff [] f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [coeff_algebraMap]
  | grade1 a => simp [coeff_ι]
  | mul x y ihx ihy =>
    rw [map_mul, ihx, ihy, coeff_mul]
    simp
  | add x y ihx ihy =>
    rw [map_add, ihx, ihy, coeff_add]

theorem isFreeRingSubalgebra_iff_isFreeAlgSubalgebra.{u, v, w}
    {K : Type u} {A : Type v} [Field K] (R : Subalgebra K (FreeAlgebra K A)) :
    IsFreeRingSubalgebra.{u, v, w} R ↔ IsFreeAlgSubalgebra.{u, v, w} R := by
  constructor
  · rintro ⟨B, ⟨e⟩⟩
    have hmap : ∀ c : K, ∃ k : K, e (algebraMap K R c) = algebraMap K (FreeAlgebra K B) k := by
      intro c
      by_cases hc : c = 0
      · subst hc; exact ⟨0, by simp⟩
      · have hu : IsUnit (e (algebraMap K R c)) :=
          (IsUnit.map (algebraMap K R) (Ne.isUnit hc)).map e.toRingHom
        obtain ⟨k, _, hk⟩ := (isUnit_iff_mem_range_algebraMap_ne_zero _).mp hu
        exact ⟨k, hk⟩
    have hmapSymm : ∀ k : K, ∃ c : K, e.symm (algebraMap K (FreeAlgebra K B) k) = algebraMap K R c := by
      intro k
      by_cases hk : k = 0
      · subst hk; exact ⟨0, by simp⟩
      · have hu : IsUnit (e.symm (algebraMap K (FreeAlgebra K B) k)) :=
          (IsUnit.map (algebraMap K (FreeAlgebra K B)) (Ne.isUnit hk)).map e.symm.toRingHom
        obtain ⟨c, _, hc⟩ := (isUnit_subalgebra_iff_mem_range_algebraMap_ne_zero R _).mp hu
        exact ⟨c, hc⟩
    let σFun : K → K := fun c => augHom K B (e (algebraMap K R c))
    let τFun : K → K := fun k => augHom K A (e.symm (algebraMap K (FreeAlgebra K B) k)).1
    have hσ_eq : ∀ c : K, e (algebraMap K R c) = algebraMap K (FreeAlgebra K B) (σFun c) := by
      intro c
      obtain ⟨k, hk⟩ := hmap c
      have haug : σFun c = k := by simp [σFun, hk]
      rw [haug, hk]
    have hτ_eq : ∀ k : K, e.symm (algebraMap K (FreeAlgebra K B) k) = algebraMap K R (τFun k) := by
      intro k
      obtain ⟨c, hc⟩ := hmapSymm k
      have haug : τFun k = c := by simp [τFun, hc]
      rw [haug, hc]
    have h_alg_inj : Function.Injective (algebraMap K (FreeAlgebra K B)) :=
      FreeAlgebra.algebraMap_leftInverse.injective
    have h_R_inj : Function.Injective (algebraMap K R) := by
      intro x y hxy
      exact h_alg_inj (by
        have := congrArg R.val hxy
        simpa using this)
    let σ : K ≃+* K :=
      { toFun := σFun
        invFun := τFun
        left_inv := fun c => by
          apply h_R_inj
          rw [← hτ_eq, ← hσ_eq, RingEquiv.symm_apply_apply]
        right_inv := fun k => by
          apply h_alg_inj
          rw [← hσ_eq, ← hτ_eq, RingEquiv.apply_symm_apply]
        map_mul' := fun x y => by
          apply h_alg_inj
          rw [← hσ_eq, map_mul, map_mul, hσ_eq, hσ_eq, map_mul]
        map_add' := fun x y => by
          apply h_alg_inj
          rw [← hσ_eq, map_add, map_add, hσ_eq, hσ_eq, map_add] }
    let er := e.trans (mapCoeffRingEquiv σ.symm)
    let e' : R ≃ₐ[K] FreeAlgebra K B :=
      { er with
        map_smul' := fun c x => by
          change er (algebraMap K R c * x) = algebraMap K (FreeAlgebra K B) c * er x
          rw [map_mul]
          congr 1
          change mapCoeffRingEquiv σ.symm (e (algebraMap K R c)) = algebraMap K (FreeAlgebra K B) c
          rw [hσ_eq, mapCoeffRingEquiv_algebraMap]
          exact congrArg (algebraMap K (FreeAlgebra K B)) (σ.left_inv c) }
    exact ⟨B, ⟨e'⟩⟩
  · rintro ⟨B, ⟨e⟩⟩
    exact ⟨B, ⟨e.toRingEquiv⟩⟩

noncomputable def freeAlgebraCongr {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂) :
    FreeAlgebra K B₁ ≃ₐ[K] FreeAlgebra K B₂ :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift K (fun b => FreeAlgebra.ι K (e b)))
    (FreeAlgebra.lift K (fun b => FreeAlgebra.ι K (e.symm b)))
    (by ext b; simp)
    (by ext b; simp)

noncomputable def letterSupp {K B : Type*} [CommSemiring K] (f : FreeAlgebra K B) : Finset B :=
  (toMA f).coeff.support.biUnion (fun w : FreeMonoid B => (FreeMonoid.toList w).toFinset)

lemma mem_adjoin_letterSupp {K B : Type*} [CommSemiring K] (f : FreeAlgebra K B) :
    f ∈ Algebra.adjoin K (FreeAlgebra.ι K '' (letterSupp f : Set B)) := by
  have hsum : ∑ w ∈ (toMA f).coeff.support,
      (toMA f).coeff w • evalWord (FreeMonoid.toList w) ∈
        Algebra.adjoin K (FreeAlgebra.ι K '' (letterSupp f : Set B)) := by
    refine Subalgebra.sum_mem _ fun w hw => Subalgebra.smul_mem _ ?_ _
    have hmem : ∀ a ∈ FreeMonoid.toList w, a ∈ letterSupp f := fun a ha =>
      Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ha⟩
    unfold evalWord
    refine Subalgebra.list_prod_mem _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Algebra.subset_adjoin ⟨a, hmem a ha, rfl⟩
  rwa [sum_coeff_evalWord] at hsum

theorem isFreeAlgSubalgebra_iff_exists_fin_basis.{u, v, w}
    {K : Type u} {A : Type v} [Field K] (Y : Set (FreeAlgebra K A)) (hY : Y.Finite) :
    IsFreeAlgSubalgebra.{u, v, w} (Algebra.adjoin K Y) ↔
      IsFreeFinAlgSubalgebra (Algebra.adjoin K Y) := by
  constructor
  · rintro ⟨B, ⟨e⟩⟩
    let S_B : Finset B :=
      hY.toFinset.attach.biUnion (fun y =>
        letterSupp (e ⟨y.1, Algebra.subset_adjoin (hY.mem_toFinset.mp y.2)⟩))
    have hadj_le :
        ∀ x : Algebra.adjoin K Y,
          e x ∈ Algebra.adjoin K (FreeAlgebra.ι K '' (S_B : Set B)) := by
      intro x
      let T : Subalgebra K (Algebra.adjoin K Y) :=
        Subalgebra.comap e.toAlgHom (Algebra.adjoin K (FreeAlgebra.ι K '' (S_B : Set B)))
      suffices hT : x ∈ T from hT
      have hTtop : T = ⊤ := by
        rw [eq_top_iff]
        intro z _
        have hsub : ∀ u : FreeAlgebra K A, u ∈ Algebra.adjoin K Y →
            ∀ hu : u ∈ Algebra.adjoin K Y, (⟨u, hu⟩ : Algebra.adjoin K Y) ∈ T := by
          intro u hu
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
          · intro y hy hu'
            change e ⟨y, hu'⟩ ∈ Algebra.adjoin K (FreeAlgebra.ι K '' (S_B : Set B))
            have hle : letterSupp (e ⟨y, hu'⟩) ⊆ S_B := by
              intro b hb
              exact Finset.mem_biUnion.mpr ⟨⟨y, hY.mem_toFinset.mpr hy⟩, Finset.mem_attach _ _, hb⟩
            exact Algebra.adjoin_mono (Set.image_mono hle) (mem_adjoin_letterSupp _)
          · intro c _
            change e (algebraMap K (Algebra.adjoin K Y) c) ∈
              Algebra.adjoin K (FreeAlgebra.ι K '' (S_B : Set B))
            rw [e.commutes]
            exact Subalgebra.algebraMap_mem _ _
          · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu12
            have h1 := ih₁ hu₁
            have h2 := ih₂ hu₂
            have : (⟨u₁ + u₂, hu12⟩ : Algebra.adjoin K Y) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
            rw [this]
            exact T.add_mem h1 h2
          · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu12
            have h1 := ih₁ hu₁
            have h2 := ih₂ hu₂
            have : (⟨u₁ * u₂, hu12⟩ : Algebra.adjoin K Y) = ⟨u₁, hu₁⟩ * ⟨u₂, hu₂⟩ := rfl
            rw [this]
            exact T.mul_mem h1 h2
        exact hsub z.1 z.2 z.2
      rw [hTtop]
      trivial
    have hB_mem : ∀ b : B, b ∈ S_B := by
      intro b
      by_contra hb
      have hmem : FreeAlgebra.ι K b ∈ Algebra.adjoin K (FreeAlgebra.ι K '' (S_B : Set B)) := by
        simpa using hadj_le (e.symm (FreeAlgebra.ι K b))
      let φ : FreeAlgebra K B →ₐ[K] K := FreeAlgebra.lift K (fun x : B => if x = b then 1 else 0)
      have heq : ∀ z ∈ Algebra.adjoin K (FreeAlgebra.ι K '' (S_B : Set B)),
          φ z = augHom K B z := by
        intro z hz
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨x, hx, rfl⟩
          simp [φ, ne_of_mem_of_not_mem hx hb]
        · intro c; simp
        · intro x y _ _ ihx ihy; simp [ihx, ihy]
        · intro x y _ _ ihx ihy; simp [ihx, ihy]
      have h10 := heq (FreeAlgebra.ι K b) hmem
      simp [φ] at h10
    have : Fintype B := ⟨S_B, hB_mem⟩
    refine ⟨Fintype.card B, ⟨e.trans (freeAlgebraCongr (Fintype.equivFin B))⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact ⟨ULift.{w} (Fin n), ⟨e.trans (freeAlgebraCongr Equiv.ulift.symm)⟩⟩

lemma IsFreeAlgSubalgebra.of_algEquiv.{u, v₁, v₂, w} {K : Type u} {A₁ : Type v₁} {A₂ : Type v₂} [CommSemiring K]
    {R₁ : Subalgebra K (FreeAlgebra K A₁)} {R₂ : Subalgebra K (FreeAlgebra K A₂)}
    (e : R₁ ≃ₐ[K] R₂) :
    IsFreeAlgSubalgebra.{_, _, w} R₁ → IsFreeAlgSubalgebra.{_, _, w} R₂ := by
  rintro ⟨B, ⟨e₁⟩⟩
  exact ⟨B, ⟨e.symm.trans e₁⟩⟩

lemma IsFreeFinAlgSubalgebra.of_algEquiv {K A₁ A₂ : Type*} [CommSemiring K]
    {R₁ : Subalgebra K (FreeAlgebra K A₁)} {R₂ : Subalgebra K (FreeAlgebra K A₂)}
    (e : R₁ ≃ₐ[K] R₂) :
    IsFreeFinAlgSubalgebra R₁ → IsFreeFinAlgSubalgebra R₂ := by
  rintro ⟨n, ⟨e₁⟩⟩
  exact ⟨n, ⟨e.symm.trans e₁⟩⟩

lemma IsFinitelyPresentedAlg.of_algEquiv {K R₁ R₂ : Type*} [Field K]
    [Ring R₁] [Ring R₂] [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂) :
    IsFinitelyPresentedAlg K R₁ → IsFinitelyPresentedAlg K R₂ := by
  rintro ⟨n, f, hf, G, hG⟩
  refine ⟨n, e.toAlgHom.comp f, e.surjective.comp hf, G, ?_⟩
  have hker : TwoSidedIdeal.ker (e.toAlgHom.comp f).toRingHom = TwoSidedIdeal.ker f.toRingHom := by
    ext x
    simp only [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.coe_comp, Function.comp_apply]
    exact e.map_eq_zero_iff
  rw [hker, hG]

noncomputable def subalgebraMapEquivOfInj {K A₁ A₂ : Type*} [CommSemiring K]
    (φ : FreeAlgebra K A₁ →ₐ[K] FreeAlgebra K A₂) (hφ : Function.Injective φ)
    (R : Subalgebra K (FreeAlgebra K A₁)) :
    R ≃ₐ[K] R.map φ :=
  (AlgEquiv.ofInjective (φ.comp R.val) (hφ.comp Subtype.val_injective)).trans
    (Subalgebra.equivOfEq _ _ (by
      ext x
      simp [Subalgebra.mem_map]))

lemma isFreeAlgSubalgebra_of_inj_subalgebra_embed.{u, v₁, v₂, w} {K : Type u} {A₁ : Type v₁} {A₂ : Type v₂} [CommSemiring K]
    (φ : FreeAlgebra K A₁ →ₐ[K] FreeAlgebra K A₂) (hφ : Function.Injective φ)
    (R : Subalgebra K (FreeAlgebra K A₁)) :
    IsFreeAlgSubalgebra.{_, _, w} R ↔ IsFreeAlgSubalgebra.{_, _, w} (R.map φ) := by
  let e := subalgebraMapEquivOfInj φ hφ R
  exact ⟨IsFreeAlgSubalgebra.of_algEquiv e, IsFreeAlgSubalgebra.of_algEquiv e.symm⟩

lemma isFreeFinAlgSubalgebra_of_inj_subalgebra_embed {K A₁ A₂ : Type*} [CommSemiring K]
    (φ : FreeAlgebra K A₁ →ₐ[K] FreeAlgebra K A₂) (hφ : Function.Injective φ)
    (R : Subalgebra K (FreeAlgebra K A₁)) :
    IsFreeFinAlgSubalgebra R ↔ IsFreeFinAlgSubalgebra (R.map φ) := by
  let e := subalgebraMapEquivOfInj φ hφ R
  exact ⟨IsFreeFinAlgSubalgebra.of_algEquiv e, IsFreeFinAlgSubalgebra.of_algEquiv e.symm⟩

lemma isFinitelyPresentedAlg_of_inj_subalgebra_embed {K A₁ A₂ : Type*} [Field K]
    (φ : FreeAlgebra K A₁ →ₐ[K] FreeAlgebra K A₂) (hφ : Function.Injective φ)
    (R : Subalgebra K (FreeAlgebra K A₁)) :
    IsFinitelyPresentedAlg K R ↔ IsFinitelyPresentedAlg K (R.map φ) := by
  let e := subalgebraMapEquivOfInj φ hφ R
  exact ⟨IsFinitelyPresentedAlg.of_algEquiv e, IsFinitelyPresentedAlg.of_algEquiv e.symm⟩

end UnitsAndBPR

/-! ### 4. Uniquely Decodable Codes and Binary Fixed-Length Block Embedding -/

section CodesAndBinaryEmbed

def IsPrefixCode {A B : Type*} (c : A → List B) : Prop :=
  (∀ a, c a ≠ []) ∧ ∀ a₁ a₂, a₁ ≠ a₂ → ¬ (c a₁ <+: c a₂)

def IsSuffixCode {A B : Type*} (c : A → List B) : Prop :=
  (∀ a, c a ≠ []) ∧ ∀ a₁ a₂, a₁ ≠ a₂ → ¬ (c a₁ <:+ c a₂)

lemma prefixCode_flatten_injective {A B : Type*} {c : A → List B} (hc : IsPrefixCode c) :
    Function.Injective (fun ws : List A => (ws.map c).flatten) := by
  intro ws₁
  induction ws₁ with
  | nil =>
    intro ws₂ h
    cases ws₂ with
    | nil => rfl
    | cons a₂ ws₂ =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      exfalso
      have : c a₂ = [] := by
        have := congrArg List.length h
        simp only [List.length_nil, List.length_append] at this
        exact List.length_eq_zero_iff.mp (by omega)
      exact hc.1 a₂ this
  | cons a₁ ws₁ ih =>
    intro ws₂ h
    cases ws₂ with
    | nil =>
      simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil] at h
      exfalso
      have : c a₁ = [] := by
        have := congrArg List.length h
        simp only [List.length_append, List.length_nil] at this
        exact List.length_eq_zero_iff.mp (by omega)
      exact hc.1 a₁ this
    | cons a₂ ws₂ =>
      simp only [List.map_cons, List.flatten_cons] at h
      have ha : a₁ = a₂ := by
        by_contra hne
        rcases List.append_eq_append_iff.mp h with ⟨_, hpre, _⟩ | ⟨_, hpre, _⟩
        · exact hc.2 a₁ a₂ hne ⟨_, hpre.symm⟩
        · exact hc.2 a₂ a₁ (Ne.symm hne) ⟨_, hpre.symm⟩
      subst ha
      congr 1
      exact ih (List.append_cancel_left h)

lemma suffixCode_flatten_injective {A B : Type*} {c : A → List B} (hc : IsSuffixCode c) :
    Function.Injective (fun ws : List A => (ws.map c).flatten) := by
  let cr : A → List B := fun a => (c a).reverse
  have hcr : IsPrefixCode cr := by
    refine ⟨fun a h => hc.1 a (List.reverse_eq_nil_iff.mp h), fun a₁ a₂ hne hpre => ?_⟩
    exact hc.2 a₁ a₂ hne (List.reverse_prefix.mp hpre)
  intro ws₁ ws₂ h
  have hrev := congrArg List.reverse h
  have hrev_eq : ∀ ws : List A, (ws.map c).flatten.reverse = (ws.reverse.map cr).flatten := by
    intro ws
    induction ws with
    | nil => simp
    | cons a ws ih => simp [cr, ih]
  rw [hrev_eq ws₁, hrev_eq ws₂] at hrev
  exact List.reverse_injective (prefixCode_flatten_injective hcr hrev)

lemma monoidLift_injective_of_flatten_injective {A B : Type*} (c : A → List B)
    (hc : Function.Injective (fun ws : List A => (ws.map c).flatten)) :
    Function.Injective (FreeMonoid.lift (fun a => FreeMonoid.ofList (c a))) := by
  intro w₁ w₂ h
  apply FreeMonoid.toListEquiv.injective
  apply hc
  have hto : ∀ w : FreeMonoid A,
      FreeMonoid.toList (FreeMonoid.lift (fun a => FreeMonoid.ofList (c a)) w) =
        ((FreeMonoid.toList w).map c).flatten := by
    intro w
    rcases w with ⟨l⟩
    induction l with
    | nil => simp
    | cons a l ih =>
      change FreeMonoid.toList (FreeMonoid.lift (fun a => FreeMonoid.ofList (c a)) (FreeMonoid.of a * FreeMonoid.ofList l)) = _
      simp only [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.toList_mul]
      rw [ih]
      simp
  have h' := congrArg FreeMonoid.toList h
  rwa [hto w₁, hto w₂] at h'

lemma algHom_injective_of_code_flatten_injective {K A B : Type*} [CommSemiring K]
    (c : A → List B)
    (hc : Function.Injective (fun ws : List A => (ws.map c).flatten)) :
    Function.Injective (FreeAlgebra.lift K (fun a => evalWord (K := K) (c a))) := by
  let m : FreeMonoid A →* FreeMonoid B := FreeMonoid.lift (fun a => FreeMonoid.ofList (c a))
  have hm : Function.Injective m := monoidLift_injective_of_flatten_injective c hc
  let φ : FreeAlgebra K A →ₐ[K] FreeAlgebra K B :=
    toMA.symm.toAlgHom.comp ((MonoidAlgebra.mapDomainAlgHom K K m).comp toMA.toAlgHom)
  have hφ_eq : φ = FreeAlgebra.lift K (fun a => evalWord (K := K) (c a)) := by
    ext a
    simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply]
    change toMA.symm (MonoidAlgebra.mapDomain m (toMA (FreeAlgebra.ι K a))) =
      evalWord (K := K) (c a)
    rw [toMA_ι, MonoidAlgebra.mapDomain_single]
    simp [m, toMA_symm_single]
  rw [← hφ_eq]
  exact toMA.symm.injective.comp ((MonoidAlgebra.mapDomain_injective hm).comp toMA.injective)

lemma prefixCode_algHom_injective {K A B : Type*} [CommSemiring K]
    {c : A → List B} (hc : IsPrefixCode c) :
    Function.Injective (FreeAlgebra.lift K (fun a => evalWord (K := K) (c a))) :=
  algHom_injective_of_code_flatten_injective c (prefixCode_flatten_injective hc)

lemma suffixCode_algHom_injective {K A B : Type*} [CommSemiring K]
    {c : A → List B} (hc : IsSuffixCode c) :
    Function.Injective (FreeAlgebra.lift K (fun a => evalWord (K := K) (c a))) :=
  algHom_injective_of_code_flatten_injective c (suffixCode_flatten_injective hc)

def binaryFixedLenCode (n : ℕ) (i : Fin n) : List (Fin 2) :=
  List.replicate i.1 0 ++ [1] ++ List.replicate (n - 1 - i.1) 0

lemma binaryFixedLenCode_length (n : ℕ) (i : Fin n) :
    (binaryFixedLenCode n i).length = n := by
  unfold binaryFixedLenCode
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

lemma binaryFixedLenCode_getElem_self (n : ℕ) (i : Fin n) :
    (binaryFixedLenCode n i)[i.1]'(by rw [binaryFixedLenCode_length]; exact i.isLt) = 1 := by
  have h1 : (List.replicate i.1 (0 : Fin 2) ++ ([1] ++ List.replicate (n - 1 - i.1) 0))[i.1]'(by
      simp) = 1 := by
    rw [List.getElem_append_right (by simp)]
    simp
  simp [binaryFixedLenCode, List.append_assoc] at h1 ⊢

lemma binaryFixedLenCode_getElem_ne (n : ℕ) (i j : Fin n) (hne : i ≠ j) :
    (binaryFixedLenCode n j)[i.1]'(by rw [binaryFixedLenCode_length]; exact i.isLt) = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
  · have h0 : (List.replicate j.1 (0 : Fin 2) ++ ([1] ++ List.replicate (n - 1 - j.1) 0))[i.1]'(by
        simp; omega) = 0 := by
      rw [List.getElem_append_left (by simp [hij])]
      simp
    simpa [binaryFixedLenCode, List.append_assoc] using h0
  · have h0 : (List.replicate j.1 (0 : Fin 2) ++ ([1] ++ List.replicate (n - 1 - j.1) 0))[i.1]'(by
        simp; omega) = 0 := by
      rw [List.getElem_append_right (by simp; omega)]
      obtain ⟨k, hk⟩ : ∃ k, i.1 - j.1 = k + 1 := ⟨i.1 - j.1 - 1, by omega⟩
      simp [hk]
    simpa [binaryFixedLenCode, List.append_assoc] using h0

lemma binaryFixedLenCode_injective (n : ℕ) :
    Function.Injective (binaryFixedLenCode n) := by
  intro i j h
  by_contra hne
  have h1 := binaryFixedLenCode_getElem_self n i
  have h0 := binaryFixedLenCode_getElem_ne n i j hne
  simp only [h] at h1
  rw [h1] at h0
  exact Fin.zero_ne_one h0.symm

lemma binaryFixedLenCode_isPrefixCode (n : ℕ) : IsPrefixCode (binaryFixedLenCode n) := by
  refine ⟨fun i h => ?_, fun i j hne ⟨t, ht⟩ => ?_⟩
  · have := congrArg List.length h
    simp [binaryFixedLenCode_length] at this
    exact absurd this (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  · have hlen : t = [] := by
      have := congrArg List.length ht
      simp only [List.length_append, binaryFixedLenCode_length] at this
      exact List.length_eq_zero_iff.mp (by omega)
    subst hlen
    rw [List.append_nil] at ht
    exact hne (binaryFixedLenCode_injective n ht)

noncomputable def binaryHomogEmbed (K : Type*) [CommSemiring K] (n : ℕ) :
    FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin 2) :=
  FreeAlgebra.lift K (fun i => evalWord (K := K) (binaryFixedLenCode n i))

lemma binaryHomogEmbed_injective (K : Type*) [CommSemiring K] (n : ℕ) :
    Function.Injective (binaryHomogEmbed K n) :=
  prefixCode_algHom_injective (binaryFixedLenCode_isPrefixCode n)

def encodeWordToBinary (n : ℕ) (w : List ℕ) : Option (List (Fin 2)) :=
  if ∀ a ∈ w, a < n then
    some (w.flatMap fun a => if ha : a < n then binaryFixedLenCode n ⟨a, ha⟩ else [])
  else
    none

def encodeRawPolyToBinary {K : Type*} (n : ℕ) (p : RawPoly ℕ K) : RawPoly (Fin 2) K :=
  p.filterMap fun (w, c) => (encodeWordToBinary n w).map (fun w' => (w', c))

lemma encodeWordToBinary_some {n : ℕ} {w : List ℕ} (hw : ∀ a ∈ w, a < n) :
    encodeWordToBinary n w =
      some (w.flatMap fun a => if ha : a < n then binaryFixedLenCode n ⟨a, ha⟩ else []) :=
  ite_eq_left hw

lemma encodeWordToBinary_length {n : ℕ} {w : List ℕ} {w' : List (Fin 2)}
    (h : encodeWordToBinary n w = some w') :
    w'.length = w.length * n := by
  unfold encodeWordToBinary at h
  split_ifs at h with hw
  cases h
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : a < n := hw a List.mem_cons_self
    have hwt : ∀ b ∈ w, b < n := fun b hb => hw b (List.mem_cons_of_mem a hb)
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      dite_eq_left ha, binaryFixedLenCode_length, ih hwt]
    ring

lemma encodeRawPolyToBinary_isSyntacticHomog {K : Type*} (n : ℕ) {p : RawPoly ℕ K}
    (hp : IsSyntacticHomog p) :
    IsSyntacticHomog (encodeRawPolyToBinary n p) := by
  rcases hp with ⟨d, hd⟩
  refine ⟨d * n, fun t ht => ?_⟩
  unfold encodeRawPolyToBinary at ht
  rw [List.mem_filterMap] at ht
  rcases ht with ⟨⟨w, c⟩, hmem, hsome⟩
  simp only [Option.map_eq_some_iff] at hsome
  rcases hsome with ⟨w', hw', rfl⟩
  rw [encodeWordToBinary_length hw', hd ⟨w, c⟩ hmem]

lemma encodeRawPolyToBinary_deg_le {K : Type*} (n : ℕ) {p : RawPoly ℕ K} {d : ℕ}
    (hp : ∀ t ∈ p, t.1.length ≤ d) :
    ∀ t ∈ encodeRawPolyToBinary n p, t.1.length ≤ d * n := by
  intro t ht
  unfold encodeRawPolyToBinary at ht
  rw [List.mem_filterMap] at ht
  rcases ht with ⟨⟨w, c⟩, hmem, hsome⟩
  simp only [Option.map_eq_some_iff] at hsome
  rcases hsome with ⟨w', hw', rfl⟩
  rw [encodeWordToBinary_length hw']
  exact Nat.mul_le_mul_right n (hp ⟨w, c⟩ hmem)

lemma evalRawPoly_encodeRawPolyToBinary {K : Type*} [CommSemiring K] (n : ℕ)
    (p : RawPoly ℕ K) :
    evalRawPoly (encodeRawPolyToBinary n p) = binaryHomogEmbed K n (evalRawPolyFin n p) := by
  have hword_some : ∀ w : List ℕ, (hw : ∀ a ∈ w, a < n) →
      binaryHomogEmbed K n (liftWordFin n w) =
        evalWord (w.flatMap fun a => if ha : a < n then binaryFixedLenCode n ⟨a, ha⟩ else []) := by
    intro w
    induction w with
    | nil => intro _; simp [liftWordFin, evalWord_nil]
    | cons a w ih =>
      intro hw
      have ha : a < n := hw a List.mem_cons_self
      have hwt : ∀ b ∈ w, b < n := fun b hb => hw b (List.mem_cons_of_mem a hb)
      simp only [liftWordFin, List.map_cons, List.prod_cons, dite_eq_left ha, map_mul,
        binaryHomogEmbed, FreeAlgebra.lift_ι_apply, List.flatMap_cons, evalWord_append]
      congr 1
      exact ih hwt
  have hword_none : ∀ w : List ℕ, (∃ a ∈ w, ¬ a < n) →
      binaryHomogEmbed K n (liftWordFin n w) = 0 := by
    intro w
    induction w with
    | nil => rintro ⟨a, ha, _⟩; cases ha
    | cons a w ih =>
      rintro ⟨b, hb, hbn⟩
      simp only [liftWordFin, List.map_cons, List.prod_cons]
      by_cases ha : a < n
      · have hmem : b ∈ w := by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd ha hbn
          · exact hb'
        have ihw := ih ⟨b, hmem, hbn⟩
        simp only [dite_eq_left ha, map_mul]
        change binaryHomogEmbed K n (FreeAlgebra.ι K ⟨a, ha⟩) *
            binaryHomogEmbed K n (liftWordFin n w) = 0
        rw [ihw, mul_zero]
      · simp [dite_eq_right ha]
  have hword : ∀ w : List ℕ,
      binaryHomogEmbed K n (liftWordFin n w) =
        match encodeWordToBinary n w with
        | some w' => evalWord w'
        | none => 0 := by
    intro w
    by_cases hw : ∀ a ∈ w, a < n
    · rw [encodeWordToBinary_some hw]
      exact hword_some w hw
    · have hnone : encodeWordToBinary n w = none := ite_eq_right hw
      rw [hnone]
      have hex : ∃ a ∈ w, ¬ a < n := by simpa [not_forall] using hw
      exact hword_none w hex
  induction p with
  | nil => simp [encodeRawPolyToBinary, evalRawPoly, evalRawPolyFin]
  | cons t ts ih =>
    rcases t with ⟨w, c⟩
    simp only [encodeRawPolyToBinary, List.filterMap_cons, evalRawPoly, evalRawPolyFin,
      List.map_cons, List.sum_cons, map_add, map_smul]
    change (List.map (fun x => x.2 • evalWord x.1)
        (List.filterMap (fun x => (encodeWordToBinary n x.1).map (fun w' => (w', x.2)))
          ((w, c) :: ts))).sum =
      c • binaryHomogEmbed K n (liftWordFin n w) + binaryHomogEmbed K n (evalRawPolyFin n ts)
    rw [List.filterMap_cons, hword w]
    cases henc : encodeWordToBinary n w with
    | none =>
      simp only [Option.map_none, smul_zero, zero_add]
      change evalRawPoly (encodeRawPolyToBinary n ts) = binaryHomogEmbed K n (evalRawPolyFin n ts)
      exact ih
    | some w' =>
      simp only [Option.map_some, List.map_cons, List.sum_cons]
      change c • evalWord w' + evalRawPoly (encodeRawPolyToBinary n ts) =
        c • evalWord w' + binaryHomogEmbed K n (evalRawPolyFin n ts)
      rw [ih]

end CodesAndBinaryEmbed

/-! ### 5. Degree `≤ 1` Free Theorem and `R_+ / R_+^2` Algebra-Independence Criterion -/

section DegOneAndAugmentation
open scoped Classical

noncomputable def stripPrefix {K A : Type*} [CommSemiring K] (p : List A) :
    FreeAlgebra K A →ₗ[K] FreeAlgebra K A :=
  (FreeAlgebra.basisFreeMonoid K A).constr K (fun w : FreeMonoid A =>
    if p <+: FreeMonoid.toList w then evalWord ((FreeMonoid.toList w).drop p.length) else 0)

lemma stripPrefix_evalWord {K A : Type*} [CommSemiring K] (p w : List A) :
    stripPrefix (K := K) p (evalWord w) =
      if p <+: w then evalWord (w.drop p.length) else 0 := by
  have hb : evalWord (K := K) w = FreeAlgebra.basisFreeMonoid K A (FreeMonoid.ofList w) := by
    apply toMA.injective
    rw [toMA_evalWord]
    simp [FreeAlgebra.basisFreeMonoid]
  rw [hb, stripPrefix, Module.Basis.constr_basis]

lemma coeff_stripPrefix {K A : Type*} [CommSemiring K] (p u : List A) (f : FreeAlgebra K A) :
    coeff u (stripPrefix p f) = coeff (p ++ u) f := by
  conv_lhs => rw [← sum_coeff_evalWord f]
  rw [map_sum]
  simp_rw [map_smul, stripPrefix_evalWord, coeff_sum, coeff_smul]
  conv_rhs => rw [← sum_coeff_evalWord f, coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_smul, coeff_evalWord]
  by_cases hpw : p <+: FreeMonoid.toList w
  · rw [ite_eq_left hpw, coeff_evalWord]
    rcases hpw with ⟨v, hv⟩
    have hdrop : (FreeMonoid.toList w).drop p.length = v := by
      rw [← hv, List.drop_left]
    rw [hdrop]
    have hiff : v = u ↔ FreeMonoid.toList w = p ++ u := by
      rw [← hv]
      exact ⟨fun h => by rw [h], fun h => List.append_cancel_left h⟩
    by_cases hvu : v = u
    · rw [ite_eq_left hvu, ite_eq_left (hiff.mp hvu)]
    · rw [ite_eq_right hvu, ite_eq_right (mt hiff.mpr hvu)]
  · rw [ite_eq_right hpw, coeff_zero, mul_zero, ite_eq_right, mul_zero]
    intro h
    apply hpw
    exact ⟨u, h.symm⟩

noncomputable def stripHead {K A : Type*} [CommSemiring K] (a : A) :
    FreeAlgebra K A →ₗ[K] FreeAlgebra K A :=
  stripPrefix [a]

lemma stripHead_mul_of_homogOne {K A : Type*} [CommSemiring K] (a : A)
    {x y : FreeAlgebra K A} (hx : ∀ w : List A, coeff w x ≠ 0 → w.length = 1) :
    stripHead a (x * y) = coeff [a] x • y := by
  apply ext_coeff
  intro u
  rw [stripHead, coeff_stripPrefix, List.singleton_append, coeff_mul, coeff_smul]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i hi hne
    have hi_le : i ≤ (a :: u).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hc : coeff ((a :: u).take i) x = 0
    · rw [hc, zero_mul]
    · exfalso
      have hlen := hx _ hc
      rw [List.length_take, min_eq_left hi_le] at hlen
      omega
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range, List.length_cons]
    omega

private lemma homogOne_mem_range_lift {K B A : Type*} [CommSemiring K]
    (v : B → FreeAlgebra K A)
    (hv : ∀ b : B, ∀ w : List A, coeff w (v b) ≠ 0 → w.length = 1)
    {d : ℕ} (f : FreeAlgebra K B) (hf : ∀ w : List B, coeff w f ≠ 0 → w.length = d) :
    ∀ u : List A, coeff u (FreeAlgebra.lift K v f) ≠ 0 → u.length = d := by
  have hword : ∀ w : List B, ∀ u : List A,
      coeff u (FreeAlgebra.lift K v (evalWord w)) ≠ 0 → u.length = w.length := by
    intro w
    induction w with
    | nil =>
      intro u hu
      simp only [evalWord_nil, map_one, coeff_one] at hu
      split_ifs at hu with h
      · subst h; rfl
      · exact absurd rfl hu
    | cons b w ih =>
      intro u hu
      rw [evalWord_cons, map_mul, FreeAlgebra.lift_ι_apply, coeff_mul] at hu
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 : coeff (u.take i) (v b) ≠ 0 := left_ne_zero_of_mul hi
      have h2 : coeff (u.drop i) (FreeAlgebra.lift K v (evalWord w)) ≠ 0 :=
        right_ne_zero_of_mul hi
      have hl1 := hv b _ h1
      have hl2 := ih _ h2
      have hlen := congrArg List.length (List.take_append_drop i u)
      rw [List.length_append, hl1, hl2] at hlen
      simpa [add_comm] using hlen.symm
  intro u hu
  rw [← sum_coeff_evalWord f, map_sum, coeff_sum] at hu
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [map_smul, coeff_smul] at hne
  have h2 := right_ne_zero_of_mul hne
  rw [hword (FreeMonoid.toList w) u h2]
  exact hf (FreeMonoid.toList w) (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)

private lemma decompose_homog_succ {K B : Type*} [CommSemiring K]
    {d : ℕ} (f : FreeAlgebra K B) (hf : ∀ w : List B, coeff w f ≠ 0 → w.length = d + 1) :
    ∃ (S : Finset B) (g : B → FreeAlgebra K B),
      (∀ b, ∀ u : List B, coeff u (g b) ≠ 0 → u.length = d) ∧
      f = ∑ b ∈ S, FreeAlgebra.ι K b * g b := by
  let S : Finset B := (toMA f).coeff.support.biUnion (fun w => ((FreeMonoid.toList w).take 1).toFinset)
  let g : B → FreeAlgebra K B := fun b => stripHead b f
  refine ⟨S, g, fun b u hu => ?_, ?_⟩
  · dsimp only [g] at hu
    rw [stripHead, coeff_stripPrefix, List.singleton_append] at hu
    have hlen := hf (b :: u) hu
    simpa using hlen
  · apply ext_coeff
    intro u
    rw [coeff_sum]
    cases u with
    | nil =>
      have h0 : coeff ([] : List B) f = 0 := by
        by_contra hne
        have := hf [] hne
        simp at this
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro b _
      rw [coeff_mul]
      simp [coeff_ι]
    | cons a u =>
      have ha_zero : ∀ b ∈ S, b ≠ a → coeff (a :: u) (FreeAlgebra.ι K b * g b) = 0 := by
        intro b _ hne
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        intro i hi
        have hi_le : i ≤ (a :: u).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        cases i with
        | zero => simp [coeff_ι]
        | succ i =>
          cases i with
          | zero => simp [coeff_ι, hne.symm]
          | succ i =>
            have hne1 : ((a :: u).take (i + 2)).length ≠ 1 := by
              rw [List.length_take, min_eq_left hi_le]
              omega
            rw [coeff_ι, ite_eq_right (fun h => hne1 ((congrArg List.length h).trans List.length_singleton)),
              zero_mul]
      have ha_val : coeff (a :: u) (FreeAlgebra.ι K a * g a) = coeff (a :: u) f := by
        rw [coeff_mul, Finset.sum_eq_single 1]
        · simp [coeff_ι, g, stripHead, coeff_stripPrefix]
        · intro i hi hne
          have hi_le : i ≤ (a :: u).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hlen : ((a :: u).take i).length ≠ 1 := by
            rw [List.length_take, min_eq_left hi_le]
            exact hne
          rw [coeff_ι, ite_eq_right (fun h => hlen ((congrArg List.length h).trans List.length_singleton)),
            zero_mul]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_range, List.length_cons]
          omega
      by_cases haS : a ∈ S
      · rw [Finset.sum_eq_single a (fun b hb hne => ha_zero b hb hne) (fun h => absurd haS h),
          ha_val]
      · rw [Finset.sum_eq_zero (fun b hb => ha_zero b hb (fun heq => haS (heq ▸ hb)))]
        by_contra hne
        apply haS
        refine Finset.mem_biUnion.mpr ⟨FreeMonoid.ofList (a :: u),
          Finsupp.mem_support_iff.mpr hne, ?_⟩
        simp

theorem lift_injective_of_linearIndependent_homogOne {K B A : Type*} [CommRing K]
    (v : B → FreeAlgebra K A)
    (hv_indep : LinearIndependent K v)
    (hv_deg : ∀ b : B, ∀ w : List A, coeff w (v b) ≠ 0 → w.length = 1) :
    Function.Injective (FreeAlgebra.lift K v) := by
  have hhomog : ∀ d : ℕ, ∀ f : FreeAlgebra K B,
      (∀ w : List B, coeff w f ≠ 0 → w.length = d) →
      FreeAlgebra.lift K v f = 0 → f = 0 := by
    intro d
    induction d with
    | zero =>
      intro f hf hlift
      have hdeg0 : polyDeg f = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [polyDeg_le_iff]
        intro w _
        by_contra hne
        have := hf w hne
        omega
      obtain ⟨c, rfl⟩ := (polyDeg_eq_zero_iff_mem_range_algebraMap f).mp hdeg0
      rw [AlgHom.commutes] at hlift
      rw [(FreeAlgebra.algebraMap_eq_zero_iff _).mp hlift, map_zero]
    | succ d ih =>
      intro f hf hlift
      obtain ⟨S, g, hg_deg, rfl⟩ := decompose_homog_succ f hf
      have hstrip : ∀ a : A,
          FreeAlgebra.lift K v (∑ b ∈ S, coeff [a] (v b) • g b) = 0 := by
        intro a
        have h1 : stripHead a (FreeAlgebra.lift K v (∑ b ∈ S, FreeAlgebra.ι K b * g b)) = 0 := by
          rw [hlift, map_zero]
        rw [map_sum] at h1 ⊢
        simp_rw [map_mul, FreeAlgebra.lift_ι_apply, map_sum,
          stripHead_mul_of_homogOne a (hv_deg _), ← map_smul] at h1
        exact h1
      have hsum_zero : ∀ a : A, ∑ b ∈ S, coeff [a] (v b) • g b = 0 := by
        intro a
        refine ih _ (fun u hu => ?_) (hstrip a)
        rw [coeff_sum] at hu
        obtain ⟨b, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
        rw [coeff_smul] at hne
        exact hg_deg b u (right_ne_zero_of_mul hne)
      have hg_zero : ∀ b ∈ S, g b = 0 := by
        intro b hb
        apply ext_coeff
        intro u
        rw [coeff_zero]
        have hlin : ∑ b' ∈ S, coeff u (g b') • v b' = 0 := by
          apply ext_coeff
          intro w
          rw [coeff_sum, coeff_zero]
          by_cases hw : w.length = 1
          · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw
            have hcoeff := congrArg (coeff u) (hsum_zero a)
            rw [coeff_sum, coeff_zero] at hcoeff
            simpa only [coeff_smul, mul_comm] using hcoeff
          · apply Finset.sum_eq_zero
            intro b' _
            rw [coeff_smul]
            by_cases h0 : coeff w (v b') = 0
            · rw [h0, mul_zero]
            · exact absurd (hv_deg b' w h0) hw
        exact linearIndependent_iff'.mp hv_indep S (fun b' => coeff u (g b')) hlin b hb
      exact Finset.sum_eq_zero fun b hb => by rw [hg_zero b hb, mul_zero]
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [← sum_homogPart f]
  apply Finset.sum_eq_zero
  intro d _
  refine hhomog d (homogPart d f) (fun w hw => ?_) ?_
  · rw [coeff_homogPart] at hw
    by_cases h : w.length = d
    · exact h
    · exact absurd (ite_eq_right h) hw
  · apply ext_coeff
    intro u
    rw [coeff_zero]
    have hcoeff := congrArg (coeff u) hf
    rw [coeff_zero, ← sum_homogPart f, map_sum, coeff_sum] at hcoeff
    have hdeg_homog : ∀ d' : ℕ, ∀ u' : List A,
        coeff u' (FreeAlgebra.lift K v (homogPart d' f)) ≠ 0 → u'.length = d' := by
      intro d' u' hu'
      exact homogOne_mem_range_lift v hv_deg (homogPart d' f) (fun w hw => by
        rw [coeff_homogPart] at hw
        by_cases h : w.length = d'
        · exact h
        · exact absurd (ite_eq_right h) hw) u' hu'
    by_cases hud : u.length = d
    · rw [Finset.sum_eq_single d] at hcoeff
      · exact hcoeff
      · intro d' _ hne
        by_contra h0
        exact hne (hud ▸ (hdeg_homog d' u h0).symm)
      · intro hnot
        by_contra h0
        have hlt : polyDeg f < d := by
          rw [Finset.mem_range, not_lt] at hnot
          exact Nat.lt_of_succ_le hnot
        rw [homogPart_eq_zero_of_lt hlt, map_zero, coeff_zero] at h0
        exact h0 rfl
    · by_contra h0
      exact hud (hdeg_homog d u h0)

theorem free_of_deg_le_one.{u, v} {K : Type u} {A : Type v} [Field K]
    (Y : Set (FreeAlgebra K A)) (hY : Y.Finite) (hdeg : ∀ y ∈ Y, polyDeg y ≤ 1) :
    IsFreeFinAlgSubalgebra (Algebra.adjoin K Y) := by
  let stripConst : FreeAlgebra K A → FreeAlgebra K A :=
    fun y => y - algebraMap K _ (coeff [] y)
  let Y' : Set (FreeAlgebra K A) := stripConst '' Y
  have hadj : Algebra.adjoin K Y = Algebra.adjoin K Y' := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      have h1 : stripConst y ∈ Algebra.adjoin K Y' := Algebra.subset_adjoin ⟨y, hy, rfl⟩
      have h2 : algebraMap K (FreeAlgebra K A) (coeff [] y) ∈ Algebra.adjoin K Y' :=
        Subalgebra.algebraMap_mem _ _
      simpa [stripConst] using Subalgebra.add_mem _ h1 h2
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      exact Subalgebra.sub_mem _ (Algebra.subset_adjoin hy) (Subalgebra.algebraMap_mem _ _)
  let S : Submodule K (FreeAlgebra K A) := Submodule.span K Y'
  have hY'_fin : Y'.Finite := hY.image stripConst
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K hY'_fin
  let n : ℕ := Module.finrank K S
  let b : Module.Basis (Fin n) K S := Module.finBasis K S
  let v : Fin n → FreeAlgebra K A := fun i => (b i).1
  have hv_indep : LinearIndependent K v :=
    b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hS_homog : ∀ x ∈ S, ∀ w : List A, coeff w x ≠ 0 → w.length = 1 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y, hy, rfl⟩ w hw
      have hdy := hdeg y hy
      cases w with
      | nil => simp [stripConst, coeff_sub, coeff_algebraMap] at hw
      | cons a w =>
        cases w with
        | nil => rfl
        | cons a' w =>
          have hc0 : coeff (a :: a' :: w) y = 0 := coeff_eq_zero_of_polyDeg_lt (by simp; omega)
          simp [stripConst, coeff_sub, coeff_algebraMap, hc0] at hw
    · intro w hw; simp [coeff_zero] at hw
    · intro x₁ x₂ _ _ ih₁ ih₂ w hw
      rw [coeff_add] at hw
      by_cases h1 : coeff w x₁ = 0
      · rw [h1, zero_add] at hw; exact ih₂ w hw
      · exact ih₁ w h1
    · intro c x₁ _ ih w hw
      rw [coeff_smul] at hw
      exact ih w (right_ne_zero_of_mul hw)
  have hv_deg : ∀ i : Fin n, ∀ w : List A, coeff w (v i) ≠ 0 → w.length = 1 :=
    fun i => hS_homog (v i) (b i).2
  have hinj : Function.Injective (FreeAlgebra.lift K v) :=
    lift_injective_of_linearIndependent_homogOne v hv_indep hv_deg
  have hrange : (FreeAlgebra.lift K v).range = Algebra.adjoin K Y := by
    rw [← Algebra.adjoin_range_eq_range_freeAlgebra_lift, hadj]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hmem : v i ∈ S := (b i).2
      have hsub : (S : Set (FreeAlgebra K A)) ⊆ (Algebra.adjoin K Y' : Set (FreeAlgebra K A)) := by
        change S ≤ (Algebra.adjoin K Y').toSubmodule
        rw [Submodule.span_le]
        exact Algebra.subset_adjoin
      exact hsub hmem
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      have hyS : y ∈ S := Submodule.subset_span hy
      have hsum : (∑ i : Fin n, (b.repr ⟨y, hyS⟩ i) • b i).1 = (⟨y, hyS⟩ : S).1 :=
        congrArg Subtype.val (b.sum_repr ⟨y, hyS⟩)
      have hy_eq : ∑ i : Fin n, (b.repr ⟨y, hyS⟩ i) • v i = y := by
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
        exact hsum
      have hy_v : y ∈ Submodule.span K (Set.range v) := by
        rw [← hy_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hsub : Submodule.span K (Set.range v) ≤ (Algebra.adjoin K (Set.range v)).toSubmodule := by
        rw [Submodule.span_le]
        exact Algebra.subset_adjoin
      exact hsub hy_v
  exact ⟨n, ⟨((AlgEquiv.ofInjective (FreeAlgebra.lift K v) hinj).trans
    (Subalgebra.equivOfEq _ _ hrange)).symm⟩⟩

/-! #### Augmentation Ideal & `R_+ / R_+^2` Criterion -/

noncomputable def augSubmodule {K A : Type*} [CommRing K]
    (R : Subalgebra K (FreeAlgebra K A)) : Submodule K R :=
  LinearMap.ker ((augHom K A).comp R.val).toLinearMap

lemma mem_augSubmodule_iff {K A : Type*} [CommRing K]
    (R : Subalgebra K (FreeAlgebra K A)) (r : R) :
    r ∈ augSubmodule R ↔ coeff [] r.1 = 0 := by
  simp [augSubmodule, augHom_eq_coeff_nil]

noncomputable def augSqSubmodule {K A : Type*} [CommRing K]
    (R : Subalgebra K (FreeAlgebra K A)) : Submodule K R :=
  Submodule.span K { z : R | ∃ x ∈ augSubmodule R, ∃ y ∈ augSubmodule R, z = x * y }

lemma mem_augSqSubmodule_of_top {K B : Type*} [CommRing K] {y : FreeAlgebra K B}
    (hy0 : coeff [] y = 0) (hy1 : homogPart 1 y = 0) :
    (⟨y, Algebra.mem_top⟩ : (⊤ : Subalgebra K (FreeAlgebra K B))) ∈
      augSqSubmodule (⊤ : Subalgebra K (FreeAlgebra K B)) := by
  have hy_eq : y = ∑ w ∈ (toMA y).coeff.support,
      (toMA y).coeff w • evalWord (FreeMonoid.toList w) :=
    (sum_coeff_evalWord y).symm
  have hterm : ∀ w ∈ (toMA y).coeff.support,
      (⟨(toMA y).coeff w • evalWord (FreeMonoid.toList w), Algebra.mem_top⟩ :
          (⊤ : Subalgebra K (FreeAlgebra K B))) ∈
        augSqSubmodule (⊤ : Subalgebra K (FreeAlgebra K B)) := by
    intro w hw
    have hw_ne : coeff (FreeMonoid.toList w) y ≠ 0 := by
      simpa [coeff] using Finsupp.mem_support_iff.mp hw
    have hlen_ne0 : (FreeMonoid.toList w).length ≠ 0 := by
      intro h0
      rw [List.length_eq_zero_iff.mp h0] at hw_ne
      exact hw_ne hy0
    have hlen_ne1 : (FreeMonoid.toList w).length ≠ 1 := by
      intro h1
      have := congrArg (coeff (FreeMonoid.toList w)) hy1
      rw [coeff_homogPart, ite_eq_left h1, coeff_zero] at this
      exact hw_ne this
    rcases hlist : FreeMonoid.toList w with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
    · simp [hlist] at hlen_ne0
    · simp [hlist] at hlen_ne1
    · have hprod : (⟨(toMA y).coeff w • evalWord (b₁ :: b₂ :: rest), Algebra.mem_top⟩ :
          (⊤ : Subalgebra K (FreeAlgebra K B))) =
          ⟨(toMA y).coeff w • FreeAlgebra.ι K b₁, Algebra.mem_top⟩ *
          ⟨evalWord (b₂ :: rest), Algebra.mem_top⟩ := by
        ext
        simp [evalWord_cons]
      rw [hprod]
      apply Submodule.subset_span
      refine ⟨⟨(toMA y).coeff w • FreeAlgebra.ι K b₁, Algebra.mem_top⟩, ?_,
        ⟨evalWord (b₂ :: rest), Algebra.mem_top⟩, ?_, rfl⟩
      · rw [mem_augSubmodule_iff]
        simp [coeff_smul, coeff_ι]
      · rw [mem_augSubmodule_iff]
        simp [coeff_evalWord]
  have htop : (⟨y, Algebra.mem_top⟩ : (⊤ : Subalgebra K (FreeAlgebra K B))) =
      ∑ w ∈ (toMA y).coeff.support,
        ⟨(toMA y).coeff w • evalWord (FreeMonoid.toList w), Algebra.mem_top⟩ := by
    ext
    simpa using hy_eq
  rw [htop]
  exact Submodule.sum_mem _ hterm

private lemma min_len_mul_ge {K A : Type*} [CommSemiring K] {m₁ m₂ : ℕ}
    {f g : FreeAlgebra K A}
    (hf : ∀ w : List A, w.length < m₁ → coeff w f = 0)
    (hg : ∀ w : List A, w.length < m₂ → coeff w g = 0) :
    ∀ w : List A, w.length < m₁ + m₂ → coeff w (f * g) = 0 := by
  intro w hw
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : i < m₁
  · have hlen : (w.take i).length < m₁ := by
      rw [List.length_take, min_eq_left hi_le]
      exact h1
    rw [hf _ hlen, zero_mul]
  · have hlen : (w.drop i).length < m₂ := by
      rw [List.length_drop]
      omega
    rw [hg _ hlen, mul_zero]

private lemma min_len_hom_ge {K G B : Type*} [CommSemiring K]
    (h : FreeAlgebra K G →ₐ[K] FreeAlgebra K B)
    (h0 : ∀ g : G, coeff [] (h (FreeAlgebra.ι K g)) = 0) :
    ∀ (m : ℕ) (q : FreeAlgebra K G),
      (∀ w : List G, w.length < m → coeff w q = 0) →
      ∀ u : List B, u.length < m → coeff u (h q) = 0 := by
  have hword : ∀ w : List G, ∀ u : List B, u.length < w.length →
      coeff u (h (evalWord w)) = 0 := by
    intro w
    induction w with
    | nil => intro u hu; simp at hu
    | cons g w ih =>
      intro u hu
      rw [evalWord_cons, map_mul]
      refine min_len_mul_ge (m₁ := 1) (m₂ := w.length) ?_ ih u (by simpa [add_comm] using hu)
      intro v hv
      have hv0 : v = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hv0]
      exact h0 g
  intro m q hq u hu
  rw [← sum_coeff_evalWord q, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro w hw
  rw [map_smul, coeff_smul]
  have hw_len : m ≤ (FreeMonoid.toList w).length := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hw) (hq (FreeMonoid.toList w) (Nat.lt_of_not_ge hlt))
  rw [hword _ u (lt_of_lt_of_le hu hw_len), mul_zero]

private lemma hom_sub_homogOne_lift_ge {K G B : Type*} [CommRing K]
    (h : FreeAlgebra K G →ₐ[K] FreeAlgebra K B)
    (h0 : ∀ g : G, coeff [] (h (FreeAlgebra.ι K g)) = 0) :
    let h₁ : G → FreeAlgebra K B := fun g => homogPart 1 (h (FreeAlgebra.ι K g))
    let lift₁ : FreeAlgebra K G →ₐ[K] FreeAlgebra K B := FreeAlgebra.lift K h₁
    ∀ (w : List G) (u : List B), u.length ≤ w.length →
      coeff u (h (evalWord w) - lift₁ (evalWord w)) = 0 := by
  intro h₁ lift₁ w
  induction w with
  | nil =>
    intro u hu
    simp [evalWord_nil, coeff_zero]
  | cons g w ih =>
    intro u hu
    rw [evalWord_cons, map_mul, map_mul]
    have heq :
        h (FreeAlgebra.ι K g) * h (evalWord w) -
          lift₁ (FreeAlgebra.ι K g) * lift₁ (evalWord w) =
        (h (FreeAlgebra.ι K g) - h₁ g) * h (evalWord w) +
          h₁ g * (h (evalWord w) - lift₁ (evalWord w)) := by
      simp only [lift₁, FreeAlgebra.lift_ι_apply, mul_sub, sub_mul]
      abel
    rw [heq, coeff_add]
    have hdiff_g : ∀ v : List B, v.length < 2 → coeff v (h (FreeAlgebra.ι K g) - h₁ g) = 0 := by
      intro v hv
      rw [coeff_sub]
      rcases hv_cases : v.length with _ | _ | _
      · rw [List.length_eq_zero_iff.mp hv_cases, h0 g, coeff_homogPart]
        simp
      · rw [coeff_homogPart, ite_eq_left (by simp [hv_cases]), sub_self]
      · omega
    have hw_min : ∀ v : List B, v.length < w.length → coeff v (h (evalWord w)) = 0 :=
      min_len_hom_ge h h0 w.length (evalWord w) (fun v hv => by
        rw [coeff_evalWord, ite_eq_right]
        intro heq; subst heq; exact Nat.lt_irrefl _ hv)
    have h1_min : ∀ v : List B, v.length < 1 → coeff v (h₁ g) = 0 := by
      intro v hv
      have hv0 : v = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hv0, coeff_homogPart]
      simp
    have hlt1 : u.length < 2 + w.length := by simp only [List.length_cons] at hu; omega
    have hlt2 : u.length < 1 + (w.length + 1) := by simp only [List.length_cons] at hu; omega
    rw [min_len_mul_ge hdiff_g hw_min u hlt1,
      min_len_mul_ge h1_min (fun v hv => ih v (Nat.lt_succ_iff.mp hv)) u hlt2, add_zero]

theorem injective_of_aug_indep_mod_sq.{u, v, w} {K : Type u} {A : Type v} {G : Type*}
    [Field K] (R : Subalgebra K (FreeAlgebra K A))
    (hR : IsFreeAlgSubalgebra.{u, v, w} R)
    (f : FreeAlgebra K G →ₐ[K] R)
    (hf_aug : ∀ g : G, f (FreeAlgebra.ι K g) ∈ augSubmodule R)
    (hf_indep : LinearIndependent K (fun g : G => (augSqSubmodule R).mkQ (f (FreeAlgebra.ι K g)))) :
    Function.Injective f := by
  rcases hR with ⟨B, ⟨e⟩⟩
  let c₀ : B → K := fun b => augHom K A (e.symm (FreeAlgebra.ι K b)).1
  let sHom : FreeAlgebra K B →ₐ[K] FreeAlgebra K B :=
    FreeAlgebra.lift K (fun b => FreeAlgebra.ι K b + algebraMap K _ (c₀ b))
  let sInv : FreeAlgebra K B →ₐ[K] FreeAlgebra K B :=
    FreeAlgebra.lift K (fun b => FreeAlgebra.ι K b - algebraMap K _ (c₀ b))
  let s : FreeAlgebra K B ≃ₐ[K] FreeAlgebra K B :=
    AlgEquiv.ofAlgHom sHom sInv
      (by ext b; simp [sHom, sInv])
      (by ext b; simp [sHom, sInv])
  let e' : R ≃ₐ[K] FreeAlgebra K B := e.trans s
  have he'_aug : ∀ r : R, augHom K B (e' r) = augHom K A r.1 := by
    have hcomp : (augHom K B).comp sHom = (augHom K A).comp (R.val.comp e.symm.toAlgHom) := by
      ext b
      simp [sHom, c₀]
    intro r
    change ((augHom K B).comp sHom) (e r) = augHom K A r.1
    rw [hcomp]
    simp
  let h : FreeAlgebra K G →ₐ[K] FreeAlgebra K B := e'.toAlgHom.comp f
  have hh0 : ∀ g : G, coeff [] (h (FreeAlgebra.ι K g)) = 0 := by
    intro g
    rw [← augHom_eq_coeff_nil]
    change augHom K B (e' (f (FreeAlgebra.ι K g))) = 0
    rw [he'_aug, augHom_eq_coeff_nil]
    exact (mem_augSubmodule_iff R _).mp (hf_aug g)
  let h₁ : G → FreeAlgebra K B := fun g => homogPart 1 (h (FreeAlgebra.ι K g))
  have hh₁_deg : ∀ g : G, ∀ u : List B, coeff u (h₁ g) ≠ 0 → u.length = 1 := by
    intro g u hu
    rw [coeff_homogPart] at hu
    by_cases hlen : u.length = 1
    · exact hlen
    · exact absurd (ite_eq_right hlen) hu
  have hh₁_indep : LinearIndependent K h₁ := by
    rw [linearIndependent_iff']
    intro S c hc g hg
    let z : R := ∑ g' ∈ S, c g' • f (FreeAlgebra.ι K g')
    have hz_aug : z ∈ augSubmodule R :=
      Submodule.sum_mem _ fun g' _ => Submodule.smul_mem _ _ (hf_aug g')
    have he'z0 : coeff [] (e' z) = 0 := by
      rw [← augHom_eq_coeff_nil, he'_aug, augHom_eq_coeff_nil]
      exact (mem_augSubmodule_iff R z).mp hz_aug
    have he'z1 : homogPart 1 (e' z) = 0 := by
      have hez : e' z = ∑ g' ∈ S, c g' • h (FreeAlgebra.ι K g') := by
        simp [z, h, map_sum, map_smul]
      rw [hez, homogPart_sum]
      simp_rw [homogPart_smul]
      exact hc
    have htop_mem : (⟨e' z, Algebra.mem_top⟩ : (⊤ : Subalgebra K (FreeAlgebra K B))) ∈
        augSqSubmodule (⊤ : Subalgebra K (FreeAlgebra K B)) :=
      mem_augSqSubmodule_of_top he'z0 he'z1
    let eTop : R ≃ₐ[K] (⊤ : Subalgebra K (FreeAlgebra K B)) :=
      e'.trans (Subalgebra.topEquiv.symm)
    have hpull : z ∈ augSqSubmodule R := by
      have himg : ∀ w : (⊤ : Subalgebra K (FreeAlgebra K B)),
          w ∈ augSqSubmodule (⊤ : Subalgebra K (FreeAlgebra K B)) →
          eTop.symm w ∈ augSqSubmodule R := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [map_mul]
          refine Submodule.subset_span ⟨eTop.symm x, ?_, eTop.symm y, ?_, rfl⟩
          · rw [mem_augSubmodule_iff, ← augHom_eq_coeff_nil, ← he'_aug]
            have : e' (eTop.symm x) = x.1 := by simp [eTop]
            rw [this, augHom_eq_coeff_nil]
            exact (mem_augSubmodule_iff _ x).mp hx
          · rw [mem_augSubmodule_iff, ← augHom_eq_coeff_nil, ← he'_aug]
            have : e' (eTop.symm y) = y.1 := by simp [eTop]
            rw [this, augHom_eq_coeff_nil]
            exact (mem_augSubmodule_iff _ y).mp hy
        · simp
        · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
        · intro k x _ ih; rw [map_smul]; exact Submodule.smul_mem _ _ ih
      have hwrap := himg ⟨e' z, Algebra.mem_top⟩ htop_mem
      have heq : eTop.symm ⟨e' z, Algebra.mem_top⟩ = z := by
        simp [eTop]
      rwa [heq] at hwrap
    have hmk : (augSqSubmodule R).mkQ z = 0 :=
      (Submodule.Quotient.mk_eq_zero (augSqSubmodule R)).mpr hpull
    have hq0 : ∑ g' ∈ S, c g' • (augSqSubmodule R).mkQ (f (FreeAlgebra.ι K g')) = 0 := by
      simpa only [z, map_sum, map_smul] using hmk
    exact linearIndependent_iff'.mp hf_indep S c hq0 g hg
  have hlift₁_inj : Function.Injective (FreeAlgebra.lift K h₁) :=
    lift_injective_of_linearIndependent_homogOne h₁ hh₁_indep hh₁_deg
  have hh_inj : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hne : (toMA p).coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      apply hp0
      apply toMA.injective
      apply MonoidAlgebra.coeff_injective
      simpa using h0
    obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image (toMA p).coeff.support
      (fun w : FreeMonoid G => (FreeMonoid.toList w).length) hne
    set d : ℕ := (FreeMonoid.toList w₀).length
    have hmin_le : ∀ w : List G, w.length < d → coeff w p = 0 := by
      intro w hlt
      by_contra hne'
      have hmem : FreeMonoid.ofList w ∈ (toMA p).coeff.support := Finsupp.mem_support_iff.mpr hne'
      have := hmin (FreeMonoid.ofList w) hmem
      exact Nat.not_le.mpr hlt this
    let pd : FreeAlgebra K G := homogPart d p
    let phi : FreeAlgebra K G := p - pd
    have hpd_ne0 : pd ≠ 0 := by
      intro h0
      have := congrArg (coeff (FreeMonoid.toList w₀)) h0
      rw [coeff_homogPart, ite_eq_left rfl, coeff_zero] at this
      exact (Finsupp.mem_support_iff.mp hw₀) this
    have hphi_min : ∀ w : List G, w.length < d + 1 → coeff w phi = 0 := by
      intro w hw
      rw [coeff_sub, coeff_homogPart]
      by_cases hwd : w.length = d
      · rw [ite_eq_left hwd, sub_self]
      · rw [ite_eq_right hwd, sub_zero]
        exact hmin_le w (by omega)
    have hh_phi_d : homogPart d (h phi) = 0 := by
      apply ext_coeff
      intro u
      rw [coeff_homogPart, coeff_zero]
      split_ifs with hu
      · exact min_len_hom_ge h hh0 (d + 1) phi hphi_min u (by omega)
      · rfl
    have hh_pd_d : homogPart d (h pd) = FreeAlgebra.lift K h₁ pd := by
      have hdiff_d : ∀ u : List B, u.length ≤ d →
          coeff u (h pd - FreeAlgebra.lift K h₁ pd) = 0 := by
        rw [← sum_coeff_evalWord pd]
        simp_rw [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, coeff_sum, coeff_smul]
        intro u hu
        apply Finset.sum_eq_zero
        intro w hw
        have hw_len : (FreeMonoid.toList w).length = d := by
          have hw' : coeff (FreeMonoid.toList w) pd ≠ 0 := by
            simpa [coeff] using Finsupp.mem_support_iff.mp hw
          rw [coeff_homogPart] at hw'
          by_cases hlen : (FreeMonoid.toList w).length = d
          · exact hlen
          · exact absurd (ite_eq_right hlen) hw'
        rw [hom_sub_homogOne_lift_ge h hh0 (FreeMonoid.toList w) u (hw_len ▸ hu), mul_zero]
      apply ext_coeff
      intro u
      rw [coeff_homogPart]
      by_cases hu : u.length = d
      · rw [ite_eq_left hu]
        have h0 := hdiff_d u (le_of_eq hu)
        rw [coeff_sub] at h0
        exact sub_eq_zero.mp h0
      · rw [ite_eq_right hu]
        symm
        by_contra hne'
        exact hu (homogOne_mem_range_lift h₁ hh₁_deg pd (fun w hw => by
          rw [coeff_homogPart] at hw
          by_cases hlen : w.length = d
          · exact hlen
          · exact absurd (ite_eq_right hlen) hw) u hne')
    have hpd_lift : FreeAlgebra.lift K h₁ pd = 0 := by
      have hp_eq : p = pd + phi := (sub_add_cancel p pd).symm.trans (add_comm _ _)
      have h0 : homogPart d (h p) = 0 := by rw [hp, homogPart_zero]
      rw [hp_eq, map_add, homogPart_add, hh_pd_d, hh_phi_d, add_zero] at h0
      exact h0
    exact hpd_ne0 (hlift₁_inj (hpd_lift.trans (map_zero _).symm))
  exact fun x y hxy => hh_inj (by simp [h, hxy])

theorem injective_of_surjective_aug_indep_mod_sq.{u, v, w} {K : Type u} {A : Type v} {G : Type*}
    [Field K] (R : Subalgebra K (FreeAlgebra K A))
    (hR : IsFreeAlgSubalgebra.{u, v, w} R)
    (f : FreeAlgebra K G →ₐ[K] R) (_hf_surj : Function.Surjective f)
    (hf_aug : ∀ g : G, f (FreeAlgebra.ι K g) ∈ augSubmodule R)
    (hf_indep : LinearIndependent K (fun g : G => (augSqSubmodule R).mkQ (f (FreeAlgebra.ι K g)))) :
    Function.Injective f :=
  injective_of_aug_indep_mod_sq R hR f hf_aug hf_indep

end DegOneAndAugmentation

end DecidingAbstractFreenessFull
