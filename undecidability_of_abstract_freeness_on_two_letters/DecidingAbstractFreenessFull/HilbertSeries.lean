module

public import DecidingAbstractFreenessFull.FreeAlgebraBasics
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreenessFull

/-! ### 1. Ambient Word-Length Graded Hilbert Series -/

section HilbertSeriesDef
open scoped Classical

def homogSubmodule {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) : Submodule K R where
  carrier := { r : R | ∀ w : List A, coeff w r.1 ≠ 0 → w.length = n }
  zero_mem' w hw := by simp [coeff_zero] at hw
  add_mem' {a b} ha hb w hw := by
    change coeff w (a.1 + b.1) ≠ 0 at hw
    rw [coeff_add] at hw
    by_cases h1 : coeff w a.1 = 0
    · rw [h1, zero_add] at hw
      exact hb w hw
    · exact ha w h1
  smul_mem' c {a} ha w hw := by
    change coeff w (c • a.1) ≠ 0 at hw
    rw [coeff_smul] at hw
    exact ha w (right_ne_zero_of_mul hw)

@[simp]
lemma mem_homogSubmodule_iff {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) (r : R) :
    r ∈ homogSubmodule R n ↔ ∀ w : List A, coeff w r.1 ≠ 0 → w.length = n :=
  Iff.rfl

private def listLenEquivFin {A : Type*} (n : ℕ) :
    { w : List A // w.length = n } ≃ (Fin n → A) where
  toFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2
      simp
  right_inv f := by
    ext i
    simp

instance homogSubmodule_finiteDimensional {K A : Type*} [Field K] [Finite A]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) :
    Module.Finite K (homogSubmodule R n) := by
  have : Finite { w : List A // w.length = n } :=
    Finite.of_equiv (Fin n → A) (listLenEquivFin n).symm
  let φ : homogSubmodule R n →ₗ[K] ({ w : List A // w.length = n } → K) :=
    { toFun := fun r w => coeff w.1 r.1.1
      map_add' := fun r s => by ext w; exact coeff_add w.1 r.1.1 s.1.1
      map_smul' := fun c r => by ext w; exact coeff_smul w.1 c r.1.1 }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    apply Subtype.ext
    apply Subtype.ext
    apply ext_coeff
    intro w
    simp only [ZeroMemClass.coe_zero, coeff_zero]
    by_cases hw : w.length = n
    · exact congrFun hr ⟨w, hw⟩
    · by_contra hne
      exact hw (r.2 w hne)
  exact Module.Finite.of_injective φ hφ

noncomputable def hilbertCoeff {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) : ℕ :=
  Module.finrank K (homogSubmodule R n)

noncomputable def hilbertSeriesInt {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (hilbertCoeff R n : ℤ))

noncomputable def hilbertSeries {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (hilbertCoeff R n : ℚ))

@[simp]
lemma coeff_hilbertSeriesInt {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) :
    PowerSeries.coeff n (hilbertSeriesInt R) = (hilbertCoeff R n : ℤ) := by
  simp [hilbertSeriesInt]

@[simp]
lemma coeff_hilbertSeries {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) :
    PowerSeries.coeff n (hilbertSeries R) = (hilbertCoeff R n : ℚ) := by
  simp [hilbertSeries]

private noncomputable def homogZeroEquivField {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) :
    homogSubmodule R 0 ≃ₗ[K] K where
  toFun r := coeff [] r.1.1
  map_add' r s := coeff_add [] r.1.1 s.1.1
  map_smul' c r := by simp [coeff_smul]
  invFun c := ⟨algebraMap K R c, fun w hw => by
    have hcoe : (algebraMap K R c : FreeAlgebra K A) = algebraMap K (FreeAlgebra K A) c := rfl
    rw [hcoe, coeff_algebraMap] at hw
    split_ifs at hw with h
    · simp [h]
    · exact absurd rfl hw⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    apply ext_coeff
    intro w
    have hcoe : (algebraMap K R (coeff [] r.1.1) : FreeAlgebra K A) =
        algebraMap K (FreeAlgebra K A) (coeff [] r.1.1) := rfl
    rw [hcoe, coeff_algebraMap]
    cases w with
    | nil => simp
    | cons a w =>
      rw [ite_eq_right (List.cons_ne_nil _ _)]
      symm
      by_contra hne
      have hlen := r.2 (a :: w) hne
      simp at hlen
  right_inv c := by
    have hcoe : (algebraMap K R c : FreeAlgebra K A) = algebraMap K (FreeAlgebra K A) c := rfl
    simp [hcoe, coeff_algebraMap]

@[simp]
lemma hilbertCoeff_zero {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) :
    hilbertCoeff R 0 = 1 := by
  unfold hilbertCoeff
  rw [(homogZeroEquivField R).finrank_eq, Module.finrank_self]

@[simp]
lemma constantCoeff_hilbertSeries {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) :
    PowerSeries.constantCoeff (hilbertSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_hilbertSeries, hilbertCoeff_zero]
  norm_num

end HilbertSeriesDef

/-! ### 2. Rationality and Algebraicity over `ℚ(t)` -/

section RationalAndAlgebraic

def IsRationalSeries (F : PowerSeries ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ)

def IsAlgebraicSeries (F : PowerSeries ℚ) : Prop :=
  ∃ A : Polynomial (Polynomial ℚ),
    A ≠ 0 ∧ Polynomial.aeval F (A.map (Polynomial.coeToPowerSeries.ringHom (R := ℚ))) = 0

lemma aeval_map_coeToPowerSeries (F : PowerSeries ℚ) (A : Polynomial (Polynomial ℚ)) :
    Polynomial.aeval F (A.map (Polynomial.coeToPowerSeries.ringHom (R := ℚ))) =
      Polynomial.aeval F A := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

lemma isAlgebraicSeries_iff_isAlgebraic {F : PowerSeries ℚ} :
    IsAlgebraicSeries F ↔ IsAlgebraic (Polynomial ℚ) F := by
  simp only [IsAlgebraicSeries, IsAlgebraic, aeval_map_coeToPowerSeries]

lemma isAlgebraicSeries_of_isRationalSeries {F : PowerSeries ℚ} :
    IsRationalSeries F → IsAlgebraicSeries F := by
  rintro ⟨P, Q, hQ0, hQF⟩
  rw [isAlgebraicSeries_iff_isAlgebraic]
  refine ⟨Polynomial.C (-P) + Polynomial.C Q * Polynomial.X, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : Polynomial (Polynomial ℚ) => p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at hcoeff
    simp only [↓reduceIte] at hcoeff
    exact hQ0 (by rw [hcoeff, Polynomial.coeff_zero])
  · simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_neg]
    change -(P : PowerSeries ℚ) + (Q : PowerSeries ℚ) * F = 0
    rw [hQF, neg_add_cancel]

lemma isRationalSeries_of_mul_eq_one_poly {H C : PowerSeries ℚ}
    (hHC : H * C = 1) (hC : ∃ Q : Polynomial ℚ, (Q : PowerSeries ℚ) = C) :
    IsRationalSeries H := by
  rcases hC with ⟨Q, rfl⟩
  refine ⟨1, Q, ?_, ?_⟩
  · intro h0
    have h1 := congrArg PowerSeries.constantCoeff hHC
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at h1
    have hQ0 : PowerSeries.coeff 0 (Q : PowerSeries ℚ) = 0 := by simpa using h0
    rw [hQ0, mul_zero] at h1
    exact zero_ne_one h1
  · rw [mul_comm, hHC, Polynomial.coe_one]

lemma isAlgebraicSeries_of_inv {F G : PowerSeries ℚ}
    (hFG : F * G = 1) : IsAlgebraicSeries F → IsAlgebraicSeries G := by
  rw [isAlgebraicSeries_iff_isAlgebraic, isAlgebraicSeries_iff_isAlgebraic]
  rintro ⟨A, hA0, hAF⟩
  let d := A.natDegree
  let B : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (A.coeff k) * Polynomial.X ^ (d - k)
  refine ⟨B, ?_, ?_⟩
  · intro hB0
    have hc0 := congrArg (fun p : Polynomial (Polynomial ℚ) => p.coeff 0) hB0
    simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc0
    have hsum : ∑ k ∈ Finset.range (d + 1), (if 0 = d - k then A.coeff k else 0) = A.coeff d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro k hk hne
        have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ite_eq_right]
        omega
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    rw [hsum] at hc0
    exact hA0 (Polynomial.leadingCoeff_eq_zero.mp hc0)
  · have hGF : G * F = 1 := by rw [mul_comm, hFG]
    have hpow : ∀ k ≤ d, G ^ d * F ^ k = G ^ (d - k) := by
      intro k hk
      calc
        G ^ d * F ^ k = G ^ (d - k + k) * F ^ k := by rw [Nat.sub_add_cancel hk]
        _ = G ^ (d - k) * (G ^ k * F ^ k) := by rw [pow_add, mul_assoc]
        _ = G ^ (d - k) * (G * F) ^ k := by rw [mul_pow]
        _ = G ^ (d - k) := by rw [hGF, one_pow, mul_one]
    have hA_eq : Polynomial.aeval F A =
        ∑ k ∈ Finset.range (d + 1), (A.coeff k : PowerSeries ℚ) * F ^ k := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rfl
    have hB_eq : Polynomial.aeval G B =
        ∑ k ∈ Finset.range (d + 1), (A.coeff k : PowerSeries ℚ) * G ^ (d - k) := by
      simp only [B, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [hB_eq]
    calc
      ∑ k ∈ Finset.range (d + 1), (A.coeff k : PowerSeries ℚ) * G ^ (d - k)
        = ∑ k ∈ Finset.range (d + 1), (A.coeff k : PowerSeries ℚ) * (G ^ d * F ^ k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hpow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      _ = G ^ d * ∑ k ∈ Finset.range (d + 1), (A.coeff k : PowerSeries ℚ) * F ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = G ^ d * Polynomial.aeval F A := by rw [← hA_eq]
      _ = 0 := by rw [hAF, mul_zero]

lemma isAlgebraicSeries_add_poly {F : PowerSeries ℚ} (P : Polynomial ℚ) :
    IsAlgebraicSeries F → IsAlgebraicSeries (F + (P : PowerSeries ℚ)) := by
  rw [isAlgebraicSeries_iff_isAlgebraic, isAlgebraicSeries_iff_isAlgebraic]
  rintro ⟨A, hA0, hAF⟩
  refine ⟨A.comp (Polynomial.X - Polynomial.C P), ?_, ?_⟩
  · intro h0
    apply hA0
    calc
      A = A.comp Polynomial.X := (Polynomial.comp_X).symm
      _ = A.comp ((Polynomial.X - Polynomial.C P).comp (Polynomial.X + Polynomial.C P)) := by
          simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      _ = (A.comp (Polynomial.X - Polynomial.C P)).comp (Polynomial.X + Polynomial.C P) :=
          (Polynomial.comp_assoc _ _ _).symm
      _ = 0 := by rw [h0, Polynomial.zero_comp]
  · rw [Polynomial.aeval_comp]
    have harg : Polynomial.aeval (F + (P : PowerSeries ℚ)) (Polynomial.X - Polynomial.C P) = F := by
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      change F + (P : PowerSeries ℚ) - (P : PowerSeries ℚ) = F
      ring
    rw [harg, hAF]

lemma transcendental_of_inv_add_poly {H C : PowerSeries ℚ} (P : Polynomial ℚ)
    (hHC : H * ((P : PowerSeries ℚ) + C) = 1) (hC : ¬ IsAlgebraicSeries C) :
    ¬ IsAlgebraicSeries H := by
  intro hH
  apply hC
  have hPC : IsAlgebraicSeries (C + (P : PowerSeries ℚ)) := by
    rw [add_comm]
    exact isAlgebraicSeries_of_inv hHC hH
  have hC' := isAlgebraicSeries_add_poly (-P) hPC
  simpa [Polynomial.coe_neg, add_assoc] using hC'

end RationalAndAlgebraic

/-! ### 3. Binary Length-`b` Homogeneous Scaling (`substPow`) -/

section SubstPow

noncomputable def substPow (b : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if b ∣ n then PowerSeries.coeff (n / b) F else 0)

@[simp]
lemma coeff_substPow (b : ℕ) (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (substPow b F) =
      if b ∣ n then PowerSeries.coeff (n / b) F else 0 := by
  simp [substPow]

@[simp]
lemma substPow_one (F : PowerSeries ℚ) : substPow 1 F = F := by
  apply PowerSeries.ext
  intro n
  simp

@[simp]
lemma substPow_C (b : ℕ) (c : ℚ) : substPow b (PowerSeries.C c) = PowerSeries.C c := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_substPow, PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    split_ifs with hdvd h0
    · exfalso
      rcases hdvd with ⟨k, hk⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        simp at hk
      have hk0 : k = 0 := by
        have : (n + 1) / b = 0 := h0
        rwa [hk, Nat.mul_div_right _ (Nat.pos_of_ne_zero hb0)] at this
      simp [hk0] at hk
    · rfl
    · rfl

@[simp]
lemma substPow_one' (b : ℕ) : substPow b 1 = 1 := by
  simpa using substPow_C b 1

@[simp]
lemma substPow_add (b : ℕ) (F G : PowerSeries ℚ) :
    substPow b (F + G) = substPow b F + substPow b G := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_substPow, map_add]
  split_ifs <;> simp

lemma substPow_mul (b : ℕ) (F G : PowerSeries ℚ) :
    substPow b (F * G) = substPow b F * substPow b G := by
  by_cases hb : b = 0
  · subst hb
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [PowerSeries.coeff_mul]
    | succ n =>
      simp only [coeff_substPow, zero_dvd_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, PowerSeries.coeff_mul]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have hp_sum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 = 0
      · have h2 : p.2 ≠ 0 := by omega
        simp [h1, h2]
      · simp [h1]
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    apply PowerSeries.ext
    intro n
    rw [coeff_substPow]
    by_cases hbn : b ∣ n
    · rw [ite_eq_left hbn]
      rcases hbn with ⟨m, rfl⟩
      rw [Nat.mul_div_right m hb_pos, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hfilter :
          ∑ p ∈ Finset.antidiagonal (b * m),
            PowerSeries.coeff p.1 (substPow b F) * PowerSeries.coeff p.2 (substPow b G) =
          ∑ p ∈ (Finset.antidiagonal (b * m)).filter (fun p => b ∣ p.1),
            PowerSeries.coeff (p.1 / b) F * PowerSeries.coeff (p.2 / b) G := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_sum : p.1 + p.2 = b * m := Finset.mem_antidiagonal.mp hp
        rw [coeff_substPow, coeff_substPow]
        by_cases hp1 : b ∣ p.1
        · have hp2 : b ∣ p.2 := (Nat.dvd_add_right hp1).mp (hp_sum ▸ dvd_mul_right b m)
          simp [hp1, hp2]
        · simp [hp1]
      rw [hfilter]
      refine Finset.sum_nbij' (fun p => (b * p.1, b * p.2)) (fun q => (q.1 / b, q.2 / b))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨?_, dvd_mul_right b p.1⟩
        calc
          b * p.1 + b * p.2 = b * (p.1 + p.2) := (Nat.mul_add b p.1 p.2).symm
          _ = b * m := by rw [hp]
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hq
        rcases hq with ⟨hq_sum, ⟨k₁, hk₁⟩⟩
        have hq2 : b ∣ q.2 := (Nat.dvd_add_right ⟨k₁, hk₁⟩).mp (hq_sum ▸ dvd_mul_right b m)
        rcases hq2 with ⟨k₂, hk₂⟩
        rw [Finset.mem_antidiagonal, hk₁, hk₂, Nat.mul_div_right _ hb_pos,
          Nat.mul_div_right _ hb_pos]
        apply Nat.mul_left_cancel hb_pos
        calc
          b * (k₁ + k₂) = b * k₁ + b * k₂ := Nat.mul_add b k₁ k₂
          _ = b * m := by rw [← hk₁, ← hk₂, hq_sum]
      · intro p _
        ext <;> simp [Nat.mul_div_right _ hb_pos]
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hq
        rcases hq with ⟨hq_sum, hq1⟩
        have hq2 : b ∣ q.2 := (Nat.dvd_add_right hq1).mp (hq_sum ▸ dvd_mul_right b m)
        ext <;> simp [Nat.mul_div_cancel' hq1, Nat.mul_div_cancel' hq2]
      · intro p _
        simp [Nat.mul_div_right _ hb_pos]
    · rw [ite_eq_right hbn, PowerSeries.coeff_mul]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      rw [coeff_substPow, coeff_substPow]
      by_cases hp1 : b ∣ p.1
      · have hp2 : ¬ b ∣ p.2 := fun hp2 => hbn (hp_sum ▸ dvd_add hp1 hp2)
        simp [hp2]
      · simp [hp1]

lemma substPow_X_pow {b : ℕ} (hb : 0 < b) (k : ℕ) :
    substPow b ((PowerSeries.X : PowerSeries ℚ) ^ k) = PowerSeries.X ^ (b * k) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_substPow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases hbn : b ∣ n
  · rw [ite_eq_left hbn]
    rcases hbn with ⟨m, rfl⟩
    rw [Nat.mul_div_right m hb]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hbm : b * m ≠ b * k := fun h => hmk (Nat.mul_left_cancel hb h)
      simp [hmk, hbm]
  · rw [ite_eq_right hbn, ite_eq_right]
    intro h
    exact hbn ⟨k, h⟩

lemma substPow_X {b : ℕ} (hb : 0 < b) :
    substPow b (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ b := by
  simpa using substPow_X_pow hb 1

lemma substPow_coe_poly {b : ℕ} (hb : 0 < b) (P : Polynomial ℚ) :
    substPow b (P : PowerSeries ℚ) = ((P.comp (Polynomial.X ^ b) : Polynomial ℚ) : PowerSeries ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.coe_add, substPow_add, Polynomial.add_comp, ihp, ihq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, substPow_mul, substPow_C, substPow_X_pow hb,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]

lemma isRationalSeries_substPow {b : ℕ} (hb : 0 < b) {F : PowerSeries ℚ} :
    IsRationalSeries F → IsRationalSeries (substPow b F) := by
  rintro ⟨P, Q, hQ0, hQF⟩
  refine ⟨P.comp (Polynomial.X ^ b), Q.comp (Polynomial.X ^ b), ?_, ?_⟩
  · have hQ_coeff : (Q.comp (Polynomial.X ^ b)).coeff 0 = Q.coeff 0 := by
      have h := congrArg (PowerSeries.coeff 0) (substPow_coe_poly hb Q)
      simpa using h.symm
    rwa [hQ_coeff]
  · rw [← substPow_coe_poly hb Q, ← substPow_coe_poly hb P, ← substPow_mul, hQF]

lemma substPow_mul_eq_one (b : ℕ) {H C : PowerSeries ℚ} (P : Polynomial ℚ)
    (hHC : H * ((P : PowerSeries ℚ) + C) = 1) :
    substPow b H * (substPow b (P : PowerSeries ℚ) + substPow b C) = 1 := by
  rw [← substPow_add, ← substPow_mul, hHC, substPow_one']

lemma infinite_support_substPow {b : ℕ} (hb : 0 < b) {C : PowerSeries ℚ}
    (hinf : Set.Infinite { n : ℕ | PowerSeries.coeff n C ≠ 0 }) :
    Set.Infinite { n : ℕ | PowerSeries.coeff n (substPow b C) ≠ 0 } := by
  have hinj : Function.Injective (fun n : ℕ => b * n) := fun _ _ h => Nat.mul_left_cancel hb h
  refine (hinf.image (fun _ _ _ _ h => hinj h)).mono ?_
  rintro m ⟨n, hn, rfl⟩
  simp only [Set.mem_ofPred_eq, coeff_substPow, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_right _ hb]
  exact hn

lemma gaps_substPow {b : ℕ} (hb : 0 < b) {C : PowerSeries ℚ}
    (hgaps : ∀ L N : ℕ, ∃ M ≥ N, ∀ k < L, PowerSeries.coeff (M + k) C = 0) :
    ∀ L N : ℕ, ∃ M ≥ N, ∀ k < L, PowerSeries.coeff (M + k) (substPow b C) = 0 := by
  intro L N
  obtain ⟨M, hMN, hM⟩ := hgaps L N
  refine ⟨b * M, le_trans hMN (Nat.le_mul_of_pos_left M hb), fun k hk => ?_⟩
  rw [coeff_substPow]
  split_ifs with hdvd
  · have hbk : b ∣ k := (Nat.dvd_add_right (dvd_mul_right b M)).mp hdvd
    rcases hbk with ⟨k', rfl⟩
    have hk'L : k' < L := lt_of_le_of_lt (Nat.le_mul_of_pos_left k' hb) hk
    have hdiv : (b * M + b * k') / b = M + k' := by
      rw [← Nat.mul_add, Nat.mul_div_right _ hb]
    rw [hdiv]
    exact hM k' hk'L
  · rfl

section HilbertBinaryEmbed
open scoped Classical

private lemma binaryHomogEmbed_evalWord {K : Type*} [CommSemiring K] (m : ℕ)
    (w : List (Fin m)) :
    binaryHomogEmbed K m (evalWord w) = evalWord (w.flatMap (binaryFixedLenCode m)) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons a w ih =>
    simp only [evalWord_cons, map_mul, binaryHomogEmbed, FreeAlgebra.lift_ι_apply,
      List.flatMap_cons, evalWord_append] at ih ⊢
    rw [ih]

private lemma length_flatMap_binaryFixedLenCode (m : ℕ) (w : List (Fin m)) :
    (w.flatMap (binaryFixedLenCode m)).length = w.length * m := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.flatMap_cons, List.length_append, binaryFixedLenCode_length,
      List.length_cons, ih]
    ring

private lemma coeff_binaryHomogEmbed_flatMap {K : Type*} [CommSemiring K] (m : ℕ)
    (f : FreeAlgebra K (Fin m)) (w : List (Fin m)) :
    coeff (w.flatMap (binaryFixedLenCode m)) (binaryHomogEmbed K m f) = coeff w f := by
  conv_lhs => rw [← sum_coeff_evalWord f]
  rw [map_sum, coeff_sum]
  simp_rw [map_smul, binaryHomogEmbed_evalWord, coeff_smul, coeff_evalWord, mul_ite, mul_one,
    mul_zero]
  have hinj := prefixCode_flatten_injective (binaryFixedLenCode_isPrefixCode m)
  by_cases hmem : FreeMonoid.ofList w ∈ (toMA f).coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · simp [coeff]
    · intro x _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      exact FreeMonoid.toListEquiv.injective (show FreeMonoid.toList x = w from hinj (by simpa [List.flatMap_def] using heq))
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro x hx
      rw [ite_eq_right]
      intro heq
      apply hmem
      have hxw : FreeMonoid.toList x = w :=
        hinj (by simpa [List.flatMap_def] using heq)
      have hxe : x = FreeMonoid.ofList w := FreeMonoid.toListEquiv.injective hxw
      exact hxe ▸ hx

private lemma exists_flatMap_of_coeff_binaryHomogEmbed_ne_zero {K : Type*} [CommSemiring K]
    (m : ℕ) {f : FreeAlgebra K (Fin m)} {u : List (Fin 2)}
    (hu : coeff u (binaryHomogEmbed K m f) ≠ 0) :
    ∃ w : List (Fin m), u = w.flatMap (binaryFixedLenCode m) ∧ coeff w f ≠ 0 := by
  rw [← sum_coeff_evalWord f, map_sum, coeff_sum] at hu
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [map_smul, binaryHomogEmbed_evalWord, coeff_smul, coeff_evalWord] at hne
  split_ifs at hne with heq
  · refine ⟨FreeMonoid.toList x, heq.symm, ?_⟩
    simpa [coeff] using Finsupp.mem_support_iff.mp hx
  · simp at hne

theorem hilbertSeries_map_binaryHomogEmbed {K : Type*} [Field K] (m : ℕ)
    (R : Subalgebra K (FreeAlgebra K (Fin m))) :
    hilbertSeries (R.map (binaryHomogEmbed K m)) = substPow (max m 1) (hilbertSeries R) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_hilbertSeries, coeff_substPow, coeff_hilbertSeries]
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.zero_max, one_dvd, ↓reduceIte, Nat.div_one]
    cases n with
    | zero =>
      simp [hilbertCoeff_zero]
    | succ n =>
      have hR0 : homogSubmodule R (n + 1) = ⊥ := by
        rw [eq_bot_iff]
        intro r hr
        apply Subtype.ext
        apply ext_coeff
        intro w
        simp only [ZeroMemClass.coe_zero, coeff_zero]
        cases w with
        | nil =>
          by_contra hne
          have hlen := hr [] hne
          simp at hlen
        | cons a _ => exact Fin.elim0 a
      have hMap0 : homogSubmodule (R.map (binaryHomogEmbed K 0)) (n + 1) = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨r, hr, hreq⟩ := Subalgebra.mem_map.mp y.2
        apply Subtype.ext
        apply ext_coeff
        intro u
        simp only [ZeroMemClass.coe_zero, coeff_zero]
        by_contra hne
        have hlen := hy u hne
        rw [← hreq] at hne
        obtain ⟨w, rfl, _⟩ := exists_flatMap_of_coeff_binaryHomogEmbed_ne_zero 0 hne
        cases w with
        | nil => simp at hlen
        | cons a _ => exact Fin.elim0 a
      rw [hilbertCoeff, hilbertCoeff, hR0, hMap0]
      simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hmax : max m 1 = m := Nat.max_eq_left hm_pos
    rw [hmax]
    by_cases hmn : m ∣ n
    · rw [ite_eq_left hmn]
      rcases hmn with ⟨k, rfl⟩
      rw [Nat.mul_div_right k hm_pos]
      let eR : R ≃ₐ[K] R.map (binaryHomogEmbed K m) :=
        subalgebraMapEquivOfInj (binaryHomogEmbed K m) (binaryHomogEmbed_injective K m) R
      have heR_val : ∀ r : R, (eR r).1 = binaryHomogEmbed K m r.1 := fun _ => rfl
      have hmem_iff : ∀ r : R,
          eR r ∈ homogSubmodule (R.map (binaryHomogEmbed K m)) (m * k) ↔
            r ∈ homogSubmodule R k := by
        intro r
        simp only [mem_homogSubmodule_iff, heR_val]
        constructor
        · intro h w hw
          have hcw : coeff (w.flatMap (binaryFixedLenCode m)) (binaryHomogEmbed K m r.1) ≠ 0 := by
            rwa [coeff_binaryHomogEmbed_flatMap]
          have hlen := h _ hcw
          rw [length_flatMap_binaryFixedLenCode] at hlen
          exact Nat.mul_right_cancel hm_pos (by linarith)
        · intro h u hu
          obtain ⟨w, rfl, hw⟩ := exists_flatMap_of_coeff_binaryHomogEmbed_ne_zero m hu
          rw [length_flatMap_binaryFixedLenCode, h w hw]
          ring
      let eHomog : homogSubmodule R k ≃ₗ[K]
          homogSubmodule (R.map (binaryHomogEmbed K m)) (m * k) :=
        { toFun := fun r => ⟨eR r.1, (hmem_iff r.1).mpr r.2⟩
          map_add' := fun r₁ r₂ => by apply Subtype.ext; exact map_add eR r₁.1 r₂.1
          map_smul' := fun c r => by apply Subtype.ext; exact map_smul eR c r.1
          invFun := fun y => ⟨eR.symm y.1, (hmem_iff (eR.symm y.1)).mp (by simp)⟩
          left_inv := fun r => by apply Subtype.ext; exact eR.symm_apply_apply r.1
          right_inv := fun y => by apply Subtype.ext; exact eR.apply_symm_apply y.1 }
      simp [hilbertCoeff, eHomog.finrank_eq]
    · rw [ite_eq_right hmn]
      have hMap0 : homogSubmodule (R.map (binaryHomogEmbed K m)) n = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨r, _, hreq⟩ := Subalgebra.mem_map.mp y.2
        apply Subtype.ext
        apply ext_coeff
        intro u
        simp only [ZeroMemClass.coe_zero, coeff_zero]
        by_contra hne
        have hlen := hy u hne
        rw [← hreq] at hne
        obtain ⟨w, rfl, _⟩ := exists_flatMap_of_coeff_binaryHomogEmbed_ne_zero m hne
        rw [length_flatMap_binaryFixedLenCode] at hlen
        exact hmn ⟨w.length, by linarith⟩
      simp [hilbertCoeff, hMap0]

end HilbertBinaryEmbed

end SubstPow

/-! ### 4. Gap Transcendence Theorem -/

section GapTranscendence

private lemma derivative_pow_ps (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.derivative (R := ℚ) (F ^ n) =
      if n = 0 then 0 else (n : PowerSeries ℚ) * F ^ (n - 1) * PowerSeries.derivative (R := ℚ) F := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, Derivation.leibniz, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      push_cast
      ring

private noncomputable def mapDeriv (B : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  B.sum (fun k p => Polynomial.C p.derivative * Polynomial.X ^ k)

private lemma mapDeriv_add (B₁ B₂ : Polynomial (Polynomial ℚ)) :
    mapDeriv (B₁ + B₂) = mapDeriv B₁ + mapDeriv B₂ := by
  unfold mapDeriv
  exact Polynomial.sum_add_index B₁ B₂ (fun k p => Polynomial.C p.derivative * Polynomial.X ^ k)
    (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma mapDeriv_monomial (n : ℕ) (a : Polynomial ℚ) :
    mapDeriv (Polynomial.monomial n a) = Polynomial.C a.derivative * Polynomial.X ^ n := by
  unfold mapDeriv
  exact Polynomial.sum_monomial_index a (fun k p => Polynomial.C p.derivative * Polynomial.X ^ k)
    (by simp)

private lemma derivative_aeval_powerSeries (F : PowerSeries ℚ) (A : Polynomial (Polynomial ℚ)) :
    PowerSeries.derivative (R := ℚ) (Polynomial.aeval F A) =
      Polynomial.aeval F (mapDeriv A) +
        Polynomial.aeval F A.derivative * PowerSeries.derivative (R := ℚ) F := by
  induction A using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, mapDeriv_add, ihp, ihq]
    ring
  | monomial n a =>
    rw [mapDeriv_monomial]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hcoe : (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) a = (a : PowerSeries ℚ) := rfl
    have hcoe_d : (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) a.derivative =
        (a.derivative : PowerSeries ℚ) := rfl
    rw [hcoe, hcoe_d, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_coe, derivative_pow_ps]
    cases n with
    | zero =>
      simp
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        map_natCast]
      ring

private lemma coeToPowerSeries_injective :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) := by
  intro p q hpq
  ext n
  have h := congrArg (PowerSeries.coeff n) hpq
  simpa using h

private lemma common_denom_fin {ι : Type*} [Fintype ι]
    (c : ι → FractionRing (Polynomial ℚ)) :
    ∃ (q : Polynomial ℚ) (r : ι → Polynomial ℚ),
      q ≠ 0 ∧ ∀ i : ι,
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q * c i =
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (r i) := by
  classical
  choose num den hden hfrac using fun i => IsFractionRing.div_surjective (Polynomial ℚ) (c i)
  let q : Polynomial ℚ := ∏ i : ι, den i
  have hq0 : q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact mem_nonZeroDivisors_iff_ne_zero.mp (hden i)
  refine ⟨q, fun i => num i * ∏ j ∈ Finset.univ.erase i, den j, hq0, fun i => ?_⟩
  have hq_split : q = den i * ∏ j ∈ Finset.univ.erase i, den j :=
    (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
  have hden_ne : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (den i) ≠ 0 := by
    intro h0
    apply mem_nonZeroDivisors_iff_ne_zero.mp (hden i)
    exact IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (by simpa using h0)
  rw [hq_split, map_mul, ← hfrac i]
  calc
    (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (den i) *
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
          (∏ j ∈ Finset.univ.erase i, den j)) *
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (num i) /
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (den i))
      = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (num i) *
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
            (∏ j ∈ Finset.univ.erase i, den j) := by
          field_simp [hden_ne]
    _ = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
          (num i * ∏ j ∈ Finset.univ.erase i, den j) := by
          rw [map_mul]

private lemma linear_dependence_over_poly_of_algebraic
    (F : PowerSeries ℚ) (hF : IsAlgebraicSeries F) :
    ∃ (d : ℕ) (p : Fin (d + 1) → Polynomial ℚ),
      (∃ i : Fin (d + 1), p i ≠ 0) ∧
      ∑ i : Fin (d + 1), (p i : PowerSeries ℚ) * (PowerSeries.derivative (R := ℚ))^[i.1] F = 0 := by
  classical
  rw [isAlgebraicSeries_iff_isAlgebraic] at hF
  have hExDeg : ∃ n : ℕ, ∃ A : Polynomial (Polynomial ℚ),
      A ≠ 0 ∧ Polynomial.aeval F A = 0 ∧ A.natDegree = n := by
    rcases hF with ⟨A, hA0, hAF⟩
    exact ⟨A.natDegree, A, hA0, hAF, rfl⟩
  let d := Nat.find hExDeg
  obtain ⟨A, hA0, hAF, hAdeg⟩ := Nat.find_spec hExDeg
  have hAdeg_d : A.natDegree = d := hAdeg
  have hd_min : ∀ B : Polynomial (Polynomial ℚ),
      B ≠ 0 → Polynomial.aeval F B = 0 → d ≤ B.natDegree :=
    fun B hB0 hBF => Nat.find_le ⟨B, hB0, hBF, rfl⟩
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hAdeg0 : A.natDegree = 0 := hAdeg_d.trans hd_eq
    have hAC : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hAdeg0
    have hcoeff0 : A.coeff 0 ≠ 0 := by
      intro h0
      apply hA0
      rw [hAC, h0, Polynomial.C_0]
    rw [hAC, Polynomial.aeval_C] at hAF
    apply hcoeff0
    exact coeToPowerSeries_injective hAF
  have hAderiv_ne : A.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial (Polynomial ℚ) => p.coeff (d - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hd_pos] at hcoeff
    have hlc : A.coeff d ≠ 0 := by
      rw [← hAdeg_d]
      exact Polynomial.leadingCoeff_ne_zero.mpr hA0
    have hnat : ((d - 1 : ℕ) : Polynomial ℚ) + 1 ≠ 0 := by
      norm_cast
    rcases mul_eq_zero.mp hcoeff with h1 | h2
    · exact hlc h1
    · exact hnat h2
  let D : PowerSeries ℚ := Polynomial.aeval F A.derivative
  let E : PowerSeries ℚ := - Polynomial.aeval F (mapDeriv A)
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hle := hd_min A.derivative hAderiv_ne hD0
    have hlt : A.derivative.natDegree < A.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega)
    omega
  have hderiv_rel : D * PowerSeries.derivative (R := ℚ) F = E := by
    have h0 := congrArg (PowerSeries.derivative (R := ℚ)) hAF
    rw [derivative_aeval_powerSeries, map_zero] at h0
    change Polynomial.aeval F (mapDeriv A) +
      D * PowerSeries.derivative (R := ℚ) F = 0 at h0
    dsimp [E]
    exact eq_neg_of_add_eq_zero_right h0
  let K₀ := FractionRing (Polynomial ℚ)
  let L₀ := FractionRing (PowerSeries ℚ)
  let ιP : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  let ιL : PowerSeries ℚ →+* L₀ := algebraMap (PowerSeries ℚ) L₀
  have hιL_inj : Function.Injective ιL := IsFractionRing.injective (PowerSeries ℚ) L₀
  have hιPL_inj : Function.Injective (ιL.comp ιP) := hιL_inj.comp coeToPowerSeries_injective
  let jK : K₀ →+* L₀ := IsFractionRing.lift hιPL_inj
  let _instAlgKL : Algebra K₀ L₀ := jK.toAlgebra
  have hjK_alg : ∀ p : Polynomial ℚ,
      jK (algebraMap (Polynomial ℚ) K₀ p) = ιL (ιP p) := by
    intro p
    change IsFractionRing.lift hιPL_inj (algebraMap (Polynomial ℚ) K₀ p) = ιL (ιP p)
    exact IsFractionRing.lift_algebraMap hιPL_inj p
  have hsmul_K₀ : ∀ (c : K₀) (x : L₀), c • x = jK c * x := fun _ _ => rfl
  let W : Submodule K₀ L₀ :=
    Submodule.span K₀ (Set.range (fun j : Fin d => (ιL F) ^ (j : ℕ)))
  have _instFinW : Module.Finite K₀ W :=
    FiniteDimensional.span_of_finite K₀ (Set.finite_range _)
  have hW_finrank : Module.finrank K₀ W ≤ d := by
    calc
      Module.finrank K₀ W
        ≤ (Set.range (fun j : Fin d => (ιL F) ^ (j : ℕ))).toFinset.card :=
          finrank_span_le_card (Set.range (fun j : Fin d => (ιL F) ^ (j : ℕ)))
      _ ≤ Fintype.card (Fin d) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = d := Fintype.card_fin d
  have hW_one : (1 : L₀) ∈ W := by
    have hmem : (ιL F) ^ (⟨0, hd_pos⟩ : Fin d).1 ∈ W :=
      Submodule.subset_span ⟨⟨0, hd_pos⟩, rfl⟩
    simpa using hmem
  have hW_pow_d : (ιL F) ^ d ∈ W := by
    have hlc : A.coeff d ≠ 0 := by
      rw [← hAdeg_d]
      exact Polynomial.leadingCoeff_ne_zero.mpr hA0
    have hA_sum : Polynomial.aeval F A =
        ∑ k ∈ Finset.range (d + 1), (A.coeff k : PowerSeries ℚ) * F ^ k := by
      rw [← hAdeg_d, Polynomial.aeval_eq_sum_range]
      rfl
    have hF_d : ιP (A.coeff d) * F ^ d =
        - ∑ k ∈ Finset.range d, ιP (A.coeff k) * F ^ k := by
      have h0 : ∑ k ∈ Finset.range (d + 1), ιP (A.coeff k) * F ^ k = 0 := by
        simpa [ιP, hA_sum] using hAF
      rw [Finset.sum_range_succ] at h0
      exact eq_neg_of_add_eq_zero_right h0
    let a_d : K₀ := algebraMap (Polynomial ℚ) K₀ (A.coeff d)
    have ha_d_ne : a_d ≠ 0 := by
      intro h0
      exact hlc (IsFractionRing.injective (Polynomial ℚ) K₀ (by simpa [a_d] using h0))
    have hL_d : jK a_d * (ιL F) ^ d =
        - ∑ j : Fin d, jK (algebraMap (Polynomial ℚ) K₀ (A.coeff j.1)) * (ιL F) ^ j.1 := by
      have h1 := congrArg ιL hF_d
      simp only [map_mul, map_pow, map_neg, map_sum] at h1
      rw [Fin.sum_univ_eq_sum_range (fun k => jK (algebraMap (Polynomial ℚ) K₀ (A.coeff k)) * (ιL F) ^ k) d]
      dsimp [a_d]
      simpa only [hjK_alg] using h1
    have hpow_eq : (ιL F) ^ d =
        ∑ j : Fin d, (-a_d⁻¹ * algebraMap (Polynomial ℚ) K₀ (A.coeff j.1)) • (ιL F) ^ j.1 := by
      calc
        (ιL F) ^ d = (jK a_d⁻¹ * jK a_d) * (ιL F) ^ d := by
            rw [← map_mul, inv_mul_cancel₀ ha_d_ne, map_one, one_mul]
        _ = jK a_d⁻¹ * (jK a_d * (ιL F) ^ d) := by ring
        _ = jK a_d⁻¹ * (- ∑ j : Fin d, jK (algebraMap (Polynomial ℚ) K₀ (A.coeff j.1)) * (ιL F) ^ j.1) := by
            rw [hL_d]
        _ = ∑ j : Fin d, (-a_d⁻¹ * algebraMap (Polynomial ℚ) K₀ (A.coeff j.1)) • (ιL F) ^ j.1 := by
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsmul_K₀, map_mul, map_neg]
            ring
    rw [hpow_eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hW_mul_F : ∀ x ∈ W, ιL F * x ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j.1 + 1 < d
      · have hmem : (ιL F) ^ (⟨j.1 + 1, hj⟩ : Fin d).1 ∈ W :=
          Submodule.subset_span ⟨⟨j.1 + 1, hj⟩, rfl⟩
        simpa [pow_succ'] using hmem
      · have hj_eq : j.1 + 1 = d := by omega
        have hmul : ιL F * (ιL F) ^ j.1 = (ιL F) ^ d := by
          rw [← pow_succ', hj_eq]
        rwa [hmul]
    · rw [mul_zero]
      exact W.zero_mem
    · intro x y _ _ ihx ihy
      rw [mul_add]
      exact W.add_mem ihx ihy
    · intro c x _ ih
      rw [mul_smul_comm]
      exact W.smul_mem c ih
  have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      have hpow_mul : ∀ k : ℕ, (ιL F) ^ k * y ∈ W := by
        intro k
        induction k with
        | zero => simpa using hy
        | succ k ih =>
          rw [pow_succ', mul_assoc]
          exact hW_mul_F _ ih
      exact hpow_mul j.1
    · rw [zero_mul]
      exact W.zero_mem
    · intro x₁ x₂ _ _ ih₁ ih₂
      rw [add_mul]
      exact W.add_mem ih₁ ih₂
    · intro c x₁ _ ih
      rw [smul_mul_assoc]
      exact W.smul_mem c ih
  have hW_inv : ∀ x ∈ W, x ≠ 0 → x⁻¹ ∈ W := by
    intro x hx hx0
    let T : W →ₗ[K₀] W :=
      { toFun := fun y => ⟨x * y.1, hW_mul x hx y.1 y.2⟩
        map_add' := fun y₁ y₂ => by apply Subtype.ext; simp [mul_add]
        map_smul' := fun c y => by apply Subtype.ext; simp }
    have hT_inj : Function.Injective T := by
      intro y₁ y₂ hy
      apply Subtype.ext
      have h := congrArg Subtype.val hy
      exact mul_left_cancel₀ hx0 h
    have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
    obtain ⟨y, hy⟩ := hT_surj ⟨1, hW_one⟩
    have hy1 : x * y.1 = 1 := congrArg Subtype.val hy
    have hy_inv : y.1 = x⁻¹ := by
      calc
        y.1 = y.1 * (x * x⁻¹) := by rw [mul_inv_cancel₀ hx0, mul_one]
        _ = (x * y.1) * x⁻¹ := by ring
        _ = x⁻¹ := by rw [hy1, one_mul]
    rw [← hy_inv]
    exact y.2
  have hW_pow_all : ∀ k : ℕ, (ιL F) ^ k ∈ W := by
    intro k
    induction k with
    | zero => simpa using hW_one
    | succ k ih =>
      rw [pow_succ']
      exact hW_mul_F _ ih
  have hW_aeval : ∀ B : Polynomial (Polynomial ℚ), ιL (Polynomial.aeval F B) ∈ W := by
    intro B
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    change ιL (ιP (B.coeff k) * F ^ k) ∈ W
    rw [map_mul, map_pow, ← hjK_alg, ← hsmul_K₀]
    exact W.smul_mem _ (hW_pow_all k)
  have hW_deriv_F : ιL (PowerSeries.derivative (R := ℚ) F) ∈ W := by
    have hD_W : ιL D ∈ W := hW_aeval A.derivative
    have hE_W : ιL E ∈ W := by
      dsimp [E]
      rw [map_neg]
      exact W.neg_mem (hW_aeval (mapDeriv A))
    have hD_L_ne : ιL D ≠ 0 := fun h0 => hD_ne (hιL_inj (by simpa using h0))
    have hrel_L := congrArg ιL hderiv_rel
    rw [map_mul] at hrel_L
    have heq : ιL (PowerSeries.derivative (R := ℚ) F) = (ιL D)⁻¹ * ιL E := by
      rw [← hrel_L, ← mul_assoc, inv_mul_cancel₀ hD_L_ne, one_mul]
    rw [heq]
    exact hW_mul _ (hW_inv _ hD_W hD_L_ne) _ hE_W
  have hW_iter : ∀ k : ℕ, ιL ((PowerSeries.derivative (R := ℚ))^[k] F) ∈ W := by
    intro k
    induction k with
    | zero =>
      simpa using hW_pow_all 1
    | succ k ih =>
      have hspan := (Submodule.mem_span_range_iff_exists_fun K₀).mp ih
      obtain ⟨c, hc⟩ := hspan
      obtain ⟨q, r, hq0, hqr⟩ := common_denom_fin c
      have hL_eq : ιL (ιP q * (PowerSeries.derivative (R := ℚ))^[k] F) =
          ιL (∑ j : Fin d, ιP (r j) * F ^ j.1) := by
        rw [map_mul, ← hjK_alg, ← hc, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, ← hjK_alg, ← hsmul_K₀, ← hsmul_K₀, smul_smul, hqr j]
      have hPS_eq : ιP q * (PowerSeries.derivative (R := ℚ))^[k] F =
          ∑ j : Fin d, ιP (r j) * F ^ j.1 := hιL_inj hL_eq
      have hPS_deriv := congrArg (PowerSeries.derivative (R := ℚ)) hPS_eq
      have hιP_deriv : ∀ p : Polynomial ℚ, PowerSeries.derivative (R := ℚ) (ιP p) = ιP p.derivative :=
        fun p => PowerSeries.derivative_coe p
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hιP_deriv, map_sum] at hPS_deriv
      have hRHS_W : ιL (∑ j : Fin d, PowerSeries.derivative (R := ℚ) (ιP (r j) * F ^ j.1)) ∈ W := by
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hιP_deriv, map_add]
        refine W.add_mem ?_ ?_
        · cases hj0 : j.1 with
          | zero => simp
          | succ m =>
            rw [derivative_pow_ps]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, map_mul, map_natCast, map_pow, ← hjK_alg, ← hsmul_K₀]
            refine W.smul_mem _ ?_
            rw [mul_assoc, ← nsmul_eq_mul]
            exact W.nsmul_mem (hW_mul _ (hW_pow_all m) _ hW_deriv_F) _
        · rw [map_mul, map_pow, mul_comm, ← hjK_alg, ← hsmul_K₀]
          exact W.smul_mem _ (hW_pow_all j.1)
      have hLHS_W : ιL (ιP q * (PowerSeries.derivative (R := ℚ))^[k + 1] F) ∈ W := by
        have hsub : ιP q * PowerSeries.derivative (R := ℚ) ((PowerSeries.derivative (R := ℚ))^[k] F) =
            (∑ j : Fin d, PowerSeries.derivative (R := ℚ) (ιP (r j) * F ^ j.1)) -
              (PowerSeries.derivative (R := ℚ))^[k] F * ιP q.derivative := by
          rw [← hPS_deriv]
          ring
        rw [Function.iterate_succ_apply', hsub, map_sub, map_mul, ← hjK_alg,
          mul_comm (ιL ((PowerSeries.derivative (R := ℚ))^[k] F)) _, ← hsmul_K₀]
        exact W.sub_mem hRHS_W (W.smul_mem _ ih)
      have hqK_ne : algebraMap (Polynomial ℚ) K₀ q ≠ 0 := by
        intro h0
        exact hq0 (IsFractionRing.injective (Polynomial ℚ) K₀ (by simpa using h0))
      have hq_mul : (algebraMap (Polynomial ℚ) K₀ q) • ιL ((PowerSeries.derivative (R := ℚ))^[k + 1] F) ∈ W := by
        rwa [hsmul_K₀, hjK_alg, ← map_mul]
      have hfinal := W.smul_mem (algebraMap (Polynomial ℚ) K₀ q)⁻¹ hq_mul
      rwa [smul_smul, inv_mul_cancel₀ hqK_ne, one_smul] at hfinal
  let v : Fin (d + 1) → W := fun i => ⟨ιL ((PowerSeries.derivative (R := ℚ))^[i.1] F), hW_iter i.1⟩
  have hnot_indep : ¬ LinearIndependent K₀ v := by
    intro hindep
    have hcard := hindep.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_indep
  push Not at hnot_indep
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnot_indep
  obtain ⟨q, p, hq0, hqp⟩ := common_denom_fin c
  have hpi₀ : p i₀ ≠ 0 := by
    intro h0
    have h1 := hqp i₀
    rw [h0, map_zero, mul_eq_zero] at h1
    rcases h1 with hqK | hc0
    · exact hq0 (IsFractionRing.injective (Polynomial ℚ) K₀ (by simpa using hqK))
    · exact hi₀ hc0
  have hsum_L : ιL (∑ i : Fin (d + 1), ιP (p i) * (PowerSeries.derivative (R := ℚ))^[i.1] F) = 0 := by
    have hc_val : (∑ i : Fin (d + 1), c i • v i).1 = 0 := by
      rw [hc_sum]
      rfl
    simp only [Submodule.coe_sum, Submodule.coe_smul, v] at hc_val
    rw [map_sum]
    calc
      ∑ i : Fin (d + 1), ιL (ιP (p i) * (PowerSeries.derivative (R := ℚ))^[i.1] F)
        = ∑ i : Fin (d + 1), jK (algebraMap (Polynomial ℚ) K₀ q) * (c i • ιL ((PowerSeries.derivative (R := ℚ))^[i.1] F)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, ← hjK_alg, ← hqp i, map_mul, hsmul_K₀]
          ring
      _ = jK (algebraMap (Polynomial ℚ) K₀ q) * ∑ i : Fin (d + 1), c i • ιL ((PowerSeries.derivative (R := ℚ))^[i.1] F) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hc_val, mul_zero]
  exact ⟨d, p, ⟨i₀, hpi₀⟩, hιL_inj (by simpa [ιP] using hsum_L)⟩

private lemma coeff_iterate_derivative (F : PowerSeries ℚ) (i n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.derivative (R := ℚ))^[i] F) =
      (Nat.descFactorial (n + i) i : ℚ) * PowerSeries.coeff (n + i) F := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (n + 1)]
    have hdesc : Nat.descFactorial (n + (i + 1)) (i + 1) =
        (n + 1) * Nat.descFactorial (n + 1 + i) i := by
      rw [show n + (i + 1) = n + 1 + i by omega, Nat.descFactorial_succ]
      simp
    rw [hdesc]
    push_cast
    rw [show n + 1 + i = n + (i + 1) by omega]
    ring

private noncomputable def fallingPoly (P : Polynomial ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => fallingPoly P k * (P - Polynomial.C (k : ℚ))

private lemma fallingPoly_eval_nat (n' m k : ℕ) :
    (fallingPoly (Polynomial.X + Polynomial.C (m : ℚ)) k).eval (n' : ℚ) =
      (Nat.descFactorial (n' + m) k : ℚ) := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, ih]
    by_cases h : k < n' + m
    · rw [Nat.descFactorial_succ]
      have hcast : ((n' + m - k : ℕ) : ℚ) = (n' : ℚ) + (m : ℚ) - (k : ℚ) := by
        rw [Nat.cast_sub (le_of_lt h), Nat.cast_add]
      push_cast
      rw [hcast]
      ring
    · have hle : n' + m ≤ k := Nat.le_of_not_lt h
      have hdesc : Nat.descFactorial (n' + m) (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hdesc, Nat.cast_zero]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq]
        push_cast
        ring
      · have hdesck : Nat.descFactorial (n' + m) k = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr hlt
        rw [hdesck, Nat.cast_zero, zero_mul]

private lemma fallingPoly_monic (c : ℚ) (k : ℕ) :
    (fallingPoly (Polynomial.X + Polynomial.C c) k).Monic := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly]
    have hlin : (Polynomial.X + Polynomial.C c - Polynomial.C (k : ℚ)).Monic := by
      rw [add_sub_assoc, ← map_sub]
      exact Polynomial.monic_X_add_C _
    exact ih.mul hlin

private lemma fallingPoly_natDegree (c : ℚ) (k : ℕ) :
    (fallingPoly (Polynomial.X + Polynomial.C c) k).natDegree = k := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly]
    have hlin_deg : (Polynomial.X + Polynomial.C c - Polynomial.C (k : ℚ)).natDegree = 1 := by
      rw [add_sub_assoc, ← map_sub]
      exact Polynomial.natDegree_X_add_C _
    have hlin_ne : Polynomial.X + Polynomial.C c - Polynomial.C (k : ℚ) ≠ 0 := by
      rw [add_sub_assoc, ← map_sub]
      exact Polynomial.X_add_C_ne_zero _
    have hfk_ne : fallingPoly (Polynomial.X + Polynomial.C c) k ≠ 0 :=
      (fallingPoly_monic c k).ne_zero
    rw [Polynomial.natDegree_mul hfk_ne hlin_ne, ih, hlin_deg]

theorem transcendental_of_infinite_support_arbitrarily_long_zero_gaps
    (F : PowerSeries ℚ)
    (hinf : Set.Infinite { n : ℕ | PowerSeries.coeff n F ≠ 0 })
    (hgaps : ∀ L N : ℕ, ∃ M ≥ N, ∀ k < L, PowerSeries.coeff (M + k) F = 0) :
    ¬ IsAlgebraicSeries F := by
  classical
  intro hF
  obtain ⟨d, p, ⟨i₀, hpi₀⟩, hrel⟩ := linear_dependence_over_poly_of_algebraic F hF
  let J : ℕ := Finset.univ.sup (fun i : Fin (d + 1) => (p i).natDegree)
  have hp_deg_le : ∀ i : Fin (d + 1), (p i).natDegree ≤ J := fun i =>
    Finset.le_sup (f := fun i : Fin (d + 1) => (p i).natDegree) (Finset.mem_univ i)
  have hcoeff_mul_poly : ∀ (i : Fin (d + 1)) (n : ℕ), J ≤ n →
      PowerSeries.coeff n ((p i : PowerSeries ℚ) * (PowerSeries.derivative (R := ℚ))^[i.1] F) =
        ∑ j ∈ Finset.range (J + 1),
          (p i).coeff j * (Nat.descFactorial (n - j + i.1) i.1 : ℚ) *
            PowerSeries.coeff (n - j + i.1) F := by
    intro i n hn
    rw [PowerSeries.coeff_mul]
    have hfilter :
        ∑ k ∈ Finset.antidiagonal n,
            PowerSeries.coeff k.1 (p i : PowerSeries ℚ) *
              PowerSeries.coeff k.2 ((PowerSeries.derivative (R := ℚ))^[i.1] F) =
          ∑ k ∈ (Finset.antidiagonal n).filter (fun k => k.1 ≤ J),
            (p i).coeff k.1 *
              PowerSeries.coeff k.2 ((PowerSeries.derivative (R := ℚ))^[i.1] F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_coe]
      by_cases hk : k.1 ≤ J
      · simp [hk]
      · have hgt : (p i).natDegree < k.1 := lt_of_le_of_lt (hp_deg_le i) (Nat.lt_of_not_ge hk)
        rw [ite_eq_right hk, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [hfilter]
    symm
    refine Finset.sum_nbij' (fun j => (j, n - j)) (fun k => k.1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨Nat.add_sub_of_le (le_trans hj_le hn), hj_le⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
    · intro j _; rfl
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hk
      ext
      · rfl
      · dsimp; omega
    · intro j _
      rw [coeff_iterate_derivative, mul_assoc]
  let Q : ℕ → Polynomial ℚ := fun m =>
    ∑ i : Fin (d + 1), ∑ j ∈ Finset.range (J + 1),
      if i.1 + J - j = m then
        Polynomial.C ((p i).coeff j) * fallingPoly (Polynomial.X + Polynomial.C (m : ℚ)) i.1
      else 0
  have hQ_rec : ∀ n' : ℕ,
      ∑ m ∈ Finset.range (d + J + 1), (Q m).eval (n' : ℚ) * PowerSeries.coeff (n' + m) F = 0 := by
    intro n'
    have hsum0 : PowerSeries.coeff (n' + J)
        (∑ i : Fin (d + 1), (p i : PowerSeries ℚ) * (PowerSeries.derivative (R := ℚ))^[i.1] F) = 0 := by
      rw [hrel, map_zero]
    rw [map_sum] at hsum0
    have hrewrite :
        ∑ i : Fin (d + 1),
          PowerSeries.coeff (n' + J) ((p i : PowerSeries ℚ) * (PowerSeries.derivative (R := ℚ))^[i.1] F) =
        ∑ m ∈ Finset.range (d + J + 1), (Q m).eval (n' : ℚ) * PowerSeries.coeff (n' + m) F := by
      have h1 : ∀ i : Fin (d + 1),
          PowerSeries.coeff (n' + J) ((p i : PowerSeries ℚ) * (PowerSeries.derivative (R := ℚ))^[i.1] F) =
            ∑ j ∈ Finset.range (J + 1),
              (p i).coeff j * (Nat.descFactorial (n' + (i.1 + J - j)) i.1 : ℚ) *
                PowerSeries.coeff (n' + (i.1 + J - j)) F := by
        intro i
        rw [hcoeff_mul_poly i (n' + J) (Nat.le_add_left J n')]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have heq : n' + J - j + i.1 = n' + (i.1 + J - j) := by omega
        rw [heq]
      simp_rw [h1]
      have h2 : ∀ (i : Fin (d + 1)) (j : ℕ), j ∈ Finset.range (J + 1) →
          (p i).coeff j * (Nat.descFactorial (n' + (i.1 + J - j)) i.1 : ℚ) *
              PowerSeries.coeff (n' + (i.1 + J - j)) F =
            ∑ m ∈ Finset.range (d + J + 1),
              if i.1 + J - j = m then
                (p i).coeff j * (Nat.descFactorial (n' + m) i.1 : ℚ) * PowerSeries.coeff (n' + m) F
              else 0 := by
        intro i j hj
        have hm_lt : i.1 + J - j < d + J + 1 := by
          have hi_lt : i.1 < d + 1 := i.isLt
          omega
        symm
        rw [Finset.sum_eq_single (i.1 + J - j)]
        · simp
        · intro m _ hne
          rw [ite_eq_right hne.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hm_lt) hnot
      calc
        ∑ i : Fin (d + 1), ∑ j ∈ Finset.range (J + 1),
            (p i).coeff j * (Nat.descFactorial (n' + (i.1 + J - j)) i.1 : ℚ) *
              PowerSeries.coeff (n' + (i.1 + J - j)) F
          = ∑ i : Fin (d + 1), ∑ j ∈ Finset.range (J + 1), ∑ m ∈ Finset.range (d + J + 1),
              if i.1 + J - j = m then
                (p i).coeff j * (Nat.descFactorial (n' + m) i.1 : ℚ) * PowerSeries.coeff (n' + m) F
              else 0 := by
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j hj => h2 i j hj
        _ = ∑ m ∈ Finset.range (d + J + 1), ∑ i : Fin (d + 1), ∑ j ∈ Finset.range (J + 1),
              if i.1 + J - j = m then
                (p i).coeff j * (Nat.descFactorial (n' + m) i.1 : ℚ) * PowerSeries.coeff (n' + m) F
              else 0 := by
              simp_rw [Finset.sum_comm (s := Finset.range (J + 1)) (t := Finset.range (d + J + 1))]
              rw [Finset.sum_comm]
        _ = ∑ m ∈ Finset.range (d + J + 1), (Q m).eval (n' : ℚ) * PowerSeries.coeff (n' + m) F := by
              refine Finset.sum_congr rfl fun m _ => ?_
              simp only [Q, Polynomial.eval_finsetSum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              split_ifs with hm
              · rw [Polynomial.eval_mul, Polynomial.eval_C, fallingPoly_eval_nat]
              · rw [Polynomial.eval_zero, zero_mul]
    rw [← hrewrite, hsum0]
  let pairs : Finset (Fin (d + 1) × ℕ) :=
    (Finset.univ ×ˢ Finset.range (J + 1)).filter (fun ij => (p ij.1).coeff ij.2 ≠ 0)
  let S : Finset ℕ := pairs.image (fun ij => ij.1.1 + J - ij.2)
  have hS_ne : S.Nonempty := by
    let j₀ := (p i₀).natDegree
    have hj₀_mem : j₀ ∈ Finset.range (J + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hp_deg_le i₀))
    have hlc₀ : (p i₀).coeff j₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpi₀
    refine ⟨i₀.1 + J - j₀, Finset.mem_image.mpr ⟨(i₀, j₀), ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i₀, hj₀_mem⟩, hlc₀⟩
  let m_max := S.max' hS_ne
  have hm_max_mem : m_max ∈ S := Finset.max'_mem S hS_ne
  have hm_max_le : m_max ≤ d + J := by
    obtain ⟨ij, _, hij⟩ := Finset.mem_image.mp hm_max_mem
    have hi_lt := ij.1.isLt
    omega
  have hQ_gt_zero : ∀ m : ℕ, m_max < m → Q m = 0 := by
    intro m hm
    dsimp [Q]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    split_ifs with heq
    · by_cases hpc : (p i).coeff j = 0
      · simp [hpc]
      · exfalso
        have hmS : m ∈ S := Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, hj⟩, hpc⟩, heq⟩
        have hle := Finset.le_max' S m hmS
        omega
    · rfl
  let T : Finset (Fin (d + 1)) :=
    (pairs.filter (fun ij => ij.1.1 + J - ij.2 = m_max)).image Prod.fst
  have hT_ne : T.Nonempty := by
    obtain ⟨ij, hij, hm_eq⟩ := Finset.mem_image.mp hm_max_mem
    exact ⟨ij.1, Finset.mem_image.mpr ⟨ij, Finset.mem_filter.mpr ⟨hij, hm_eq⟩, rfl⟩⟩
  let i_max := T.max' hT_ne
  have hi_max_mem : i_max ∈ T := Finset.max'_mem T hT_ne
  have hex_j_max : ∃ j_max ∈ Finset.range (J + 1),
      i_max.1 + J - j_max = m_max ∧ (p i_max).coeff j_max ≠ 0 := by
    obtain ⟨⟨i', j'⟩, hij', hi'_eq⟩ := Finset.mem_image.mp hi_max_mem
    rw [Finset.mem_filter] at hij'
    rcases hij' with ⟨hp_mem, hm_eq⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp_mem
    dsimp at hi'_eq hm_eq
    subst hi'_eq
    exact ⟨j', hp_mem.1.2, hm_eq, hp_mem.2⟩
  obtain ⟨j_max, hj_max_mem, hj_max_eq, hj_max_ne⟩ := hex_j_max
  have hj_max_le : j_max ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_max_mem)
  have hQ_max_ne : Q m_max ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff i_max.1) h0
    rw [Polynomial.coeff_zero] at hcoeff
    dsimp [Q] at hcoeff
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hsum_i :
        (∑ i : Fin (d + 1),
          (∑ j ∈ Finset.range (J + 1),
            if i.1 + J - j = m_max then
              Polynomial.C ((p i).coeff j) *
                fallingPoly (Polynomial.X + Polynomial.C (m_max : ℚ)) i.1
            else 0).coeff i_max.1) =
        (p i_max).coeff j_max := by
      rw [Finset.sum_eq_single i_max]
      · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j_max]
        · rw [ite_eq_left hj_max_eq, Polynomial.coeff_C_mul]
          have hdeg_eq : (fallingPoly (Polynomial.X + Polynomial.C (m_max : ℚ)) i_max.1).natDegree =
              i_max.1 := fallingPoly_natDegree _ _
          have hmonic : (fallingPoly (Polynomial.X + Polynomial.C (m_max : ℚ)) i_max.1).Monic :=
            fallingPoly_monic _ _
          have hlc1 : (fallingPoly (Polynomial.X + Polynomial.C (m_max : ℚ)) i_max.1).coeff i_max.1 = 1 := by
            have hl := hmonic.leadingCoeff
            rw [Polynomial.leadingCoeff, hdeg_eq] at hl
            exact hl
          rw [hlc1, mul_one]
        · intro j hj hne
          split_ifs with heq
          · exfalso
            have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            apply hne
            omega
          · simp
        · intro hnot
          exact absurd hj_max_mem hnot
      · intro i _ hne
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro j hj
        split_ifs with heq
        · by_cases hpc : (p i).coeff j = 0
          · simp [hpc]
          · have hiT : i ∈ T := Finset.mem_image.mpr
              ⟨(i, j), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, hj⟩, hpc⟩,
                  heq⟩, rfl⟩
            have hle : i ≤ i_max := Finset.le_max' T i hiT
            have hlt : i.1 < i_max.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
            have hdeg_le : (Polynomial.C ((p i).coeff j) *
                fallingPoly (Polynomial.X + Polynomial.C (m_max : ℚ)) i.1).natDegree < i_max.1 := by
              refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
              rwa [fallingPoly_natDegree]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_le
        · simp
      · intro hnot
        exact absurd (Finset.mem_univ i_max) hnot
    rw [hsum_i] at hcoeff
    exact hj_max_ne hcoeff
  let N₀ : ℕ := (Q m_max).roots.toFinset.sup Nat.ceil + 1
  have hQ_nonzero_ge : ∀ n' : ℕ, N₀ ≤ n' → (Q m_max).eval (n' : ℚ) ≠ 0 := by
    intro n' hn' heval
    have hmem : (n' : ℚ) ∈ (Q m_max).roots := (Polynomial.mem_roots hQ_max_ne).mpr heval
    have hmem_fin : (n' : ℚ) ∈ (Q m_max).roots.toFinset := Multiset.mem_toFinset.mpr hmem
    have hceil : Nat.ceil (n' : ℚ) ≤ (Q m_max).roots.toFinset.sup Nat.ceil :=
      Finset.le_sup hmem_fin
    rw [Nat.ceil_natCast] at hceil
    omega
  obtain ⟨M, hMN₀, hM_gap⟩ := hgaps (m_max + 1) N₀
  have hzero_all : ∀ r : ℕ, PowerSeries.coeff (M + r) F = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r < m_max + 1
      · exact hM_gap r hr
      · let n' : ℕ := M + r - m_max
        have hn'_ge : N₀ ≤ n' := by omega
        have hn'_eq : n' + m_max = M + r := by omega
        have hrec := hQ_rec n'
        have hsplit :
            ∑ m ∈ Finset.range (d + J + 1),
                (Q m).eval (n' : ℚ) * PowerSeries.coeff (n' + m) F =
              (Q m_max).eval (n' : ℚ) * PowerSeries.coeff (n' + m_max) F := by
          rw [Finset.sum_eq_single m_max]
          · intro m hm hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hr' : n' + m - M < r := by omega
              have hMeq : n' + m = M + (n' + m - M) := by omega
              rw [hMeq, ih _ hr', mul_zero]
            · rw [hQ_gt_zero m hgt, Polynomial.eval_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_max_le)) hnot
        rw [hsplit, hn'_eq] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left (hQ_nonzero_ge n' hn'_ge)
  have hsub_fin : { n : ℕ | PowerSeries.coeff n F ≠ 0 } ⊆ Finset.range M := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hMn : M ≤ n := Nat.le_of_not_lt hge
    have h0 := hzero_all (n - M)
    rw [Nat.add_sub_cancel' hMn] at h0
    exact hn h0
  exact hinf ((Finset.range M).finite_toSet.subset hsub_fin)

end GapTranscendence

/-! ### 5. Hilbert-Series Decision Predicates (Theorem 2) -/

section DecisionPredicates

def RatHilbertQuadBinomPred (K : Type*) [Field K] (x : QuadBinomInput) : Prop :=
  IsRationalSeries (hilbertSeries (adjoinQuadBinom K x))

def AlgHilbertQuadBinomPred (K : Type*) [Field K] (x : QuadBinomInput) : Prop :=
  IsAlgebraicSeries (hilbertSeries (adjoinQuadBinom K x))

def RatHilbertTwoLetterHomogPred (K : Type*) [Field K] (Y : HomogTwoLetterInput K) : Prop :=
  IsRationalSeries (hilbertSeries (adjoinRawPolyList Y.1))

def AlgHilbertTwoLetterHomogPred (K : Type*) [Field K] (Y : HomogTwoLetterInput K) : Prop :=
  IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList Y.1))

def RatHilbertBoundedDegHomogPred (K : Type*) [Field K] (d : ℕ)
    (Y : HomogBoundedDegInput K d) : Prop :=
  IsRationalSeries (hilbertSeries (adjoinRawPolyList Y.1))

def AlgHilbertBoundedDegHomogPred (K : Type*) [Field K] (d : ℕ)
    (Y : HomogBoundedDegInput K d) : Prop :=
  IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList Y.1))

def RatHilbertFinExtHomogBoundedDegPred (p d : ℕ) [Fact p.Prime]
    (x : HomogBoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsRationalSeries (hilbertSeries (adjoinFinExt (listToPoly x.1.1) x.1.2))

def AlgHilbertFinExtHomogBoundedDegPred (p d : ℕ) [Fact p.Prime]
    (x : HomogBoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsAlgebraicSeries (hilbertSeries (adjoinFinExt (listToPoly x.1.1) x.1.2))

end DecisionPredicates

end DecidingAbstractFreenessFull

