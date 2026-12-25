module

public import CommutativeEquivalenceCounterexample.UniqueDecipherability
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Commutative Quotient, Irreducibility over `ℤ[a, b]`, Letter Probabilities,
  and Failure of Positive Factorization

This module formalizes Sections 5, 6, and 7 (positive factorization) of
*A counterexample to the commutative equivalence conjecture* (r2):
- Commutation homomorphism `commHom : MonoidAlgebra ℤ (FreeMonoid Letter) →ₐ[ℤ] MvPolynomial Letter ℤ`
  giving `oneSubAB * (polyP * polyQ) = 1 - commPoly codeC`.
- Exact bivariate coefficient representations of `polyP`, `polyQ`, `polyP * polyQ`,
  and `polyQPos`:
  - `(polyP * polyQ).coeff (abDeg 5 4) = -1`, and all other coefficients are `≥ 0` (**Section 5**).
  - `polyP.totalDegree = 10`, `polyQ.totalDegree = 10`, `¬ Associated polyP polyQ`.
  - `∀ m, 0 ≤ polyQPos.coeff m` and mean-length identity on `a + b = 1` (**Section 6**).
  - `¬ HasPositiveFactorization codeC` (**Section 7**).
- **Theorem 2 (Section 6)**: Complete irreducibility of `polyP` and `polyQ` in `ℤ[a, b]`
  via specialization `(a, b) ↦ (t, t + 1)` modulo `7` and certified Frobenius/Bézout
  coprimality for degrees `1, 2, 3, 4, 5` in `𝔽₇[t]`.
-/

namespace CommutativeEquivalenceCounterexample

/-! ## Bivariate degree helpers -/

lemma abDeg_apply_a (i j : ℕ) : abDeg i j Letter.a = i := by
  simp [abDeg]

lemma abDeg_apply_b (i j : ℕ) : abDeg i j Letter.b = j := by
  simp [abDeg]

lemma finsupp_eq_abDeg (m : Letter →₀ ℕ) : m = abDeg (m Letter.a) (m Letter.b) := by
  ext x
  cases x
  · simp [abDeg_apply_a]
  · simp [abDeg_apply_b]

lemma abDeg_inj {i₁ j₁ i₂ j₂ : ℕ} : abDeg i₁ j₁ = abDeg i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have ha := congrArg (fun f => f Letter.a) h
    have hb := congrArg (fun f => f Letter.b) h
    simp only [abDeg_apply_a, abDeg_apply_b] at ha hb
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma abDeg_add (i₁ j₁ i₂ j₂ : ℕ) :
    abDeg i₁ j₁ + abDeg i₂ j₂ = abDeg (i₁ + i₂) (j₁ + j₂) := by
  ext x
  cases x <;> simp [abDeg_apply_a, abDeg_apply_b]

lemma abDeg_sum (i j : ℕ) : (abDeg i j).sum (fun _ k => k) = i + j := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have h1 : (Finset.univ : Finset Letter) = {Letter.a, Letter.b} := rfl
  rw [h1, Finset.sum_pair (by decide : Letter.a ≠ Letter.b), abDeg_apply_a, abDeg_apply_b]

lemma monomial_abDeg_eq (i j : ℕ) (c : ℤ) :
    MvPolynomial.monomial (abDeg i j) c =
      MvPolynomial.C c * (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h1 : (Finset.univ : Finset Letter) = {Letter.a, Letter.b} := rfl
  rw [h1, Finset.prod_pair (by decide : Letter.a ≠ Letter.b), abDeg_apply_a, abDeg_apply_b]

/-! ## Commutation homomorphism `ℤ⟨a, b⟩ →ₐ[ℤ] ℤ[a, b]` -/

/-- The commutation algebra homomorphism sending `a ↦ X a` and `b ↦ X b`. -/
noncomputable def commHom :
    MonoidAlgebra ℤ (FreeMonoid Letter) →ₐ[ℤ] MvPolynomial Letter ℤ :=
  MonoidAlgebra.lift ℤ (MvPolynomial Letter ℤ) (FreeMonoid Letter)
    (FreeMonoid.lift MvPolynomial.X)

lemma freeMonoid_lift_X (w : Word) :
    FreeMonoid.lift (MvPolynomial.X (R := ℤ)) (FreeMonoid.ofList w) =
      MvPolynomial.X Letter.a ^ w.count Letter.a *
      MvPolynomial.X Letter.b ^ w.count Letter.b := by
  induction w with
  | nil =>
    have h1 : FreeMonoid.ofList ([] : Word) = 1 := rfl
    rw [h1, map_one]
    simp
  | cons x xs ih =>
    have hcons : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := by
      rw [← FreeMonoid.ofList_toList (FreeMonoid.of x * FreeMonoid.ofList xs)]
      simp [FreeMonoid.toList_mul]
    rw [hcons, map_mul, FreeMonoid.lift_eval_of, ih]
    cases x
    · simp only [List.count_cons_self, List.count_cons_of_ne (show Letter.a ≠ Letter.b by decide),
        pow_succ]
      ring
    · simp only [List.count_cons_of_ne (show Letter.b ≠ Letter.a by decide), List.count_cons_self,
        pow_succ]
      ring

lemma commHom_single (w : Word) (c : ℤ) :
    commHom (MonoidAlgebra.single (FreeMonoid.ofList w) c) =
      MvPolynomial.C c *
        (MvPolynomial.X Letter.a ^ w.count Letter.a *
         MvPolynomial.X Letter.b ^ w.count Letter.b) := by
  unfold commHom
  rw [MonoidAlgebra.lift_single, freeMonoid_lift_X, Algebra.smul_def]
  rfl

lemma commHom_ncPoly (S : Finset Word) : commHom (ncPoly S) = commPoly S := by
  unfold ncPoly commPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [commHom_single, map_one, one_mul]

lemma commHom_ncA : commHom ncA = MvPolynomial.X Letter.a + MvPolynomial.X Letter.b := by
  unfold ncA
  rw [map_add]
  have ha : FreeMonoid.of Letter.a = FreeMonoid.ofList [Letter.a] := rfl
  have hb : FreeMonoid.of Letter.b = FreeMonoid.ofList [Letter.b] := rfl
  rw [ha, hb, commHom_single, commHom_single]
  simp

lemma commHom_ncQ : commHom ncQ = polyQ := by
  unfold ncQ polyQ
  rw [map_add, map_mul, map_sub, map_one, commHom_ncPoly, commHom_ncPoly, commHom_single]
  simp [wordX]

/-- Commutative factorization `(1 - a - b) * (p * q) = 1 - \overline{C}` in `ℤ[a, b]`. -/
theorem oneSubAB_mul_polyP_polyQ :
    oneSubAB * (polyP * polyQ) = 1 - commPoly codeC := by
  have h1 : (1 : MonoidAlgebra ℤ (FreeMonoid Letter)) - ncPoly codeC =
      ncPoly setP * (1 - ncA) * ncQ := by
    rw [ncPoly_codeC_eq_ncC]
    unfold ncC
    rw [sub_add_cancel_left]
    have hneg : -(ncPoly setP * (ncA - 1) * ncQ) = ncPoly setP * (-(ncA - 1)) * ncQ := by
      rw [← neg_mul, ← mul_neg]
    rw [hneg, neg_sub]
  have h2 := congrArg commHom h1
  simp only [map_sub, map_one, map_mul, commHom_ncPoly, commHom_ncA, commHom_ncQ] at h2
  have hsub : (1 : MvPolynomial Letter ℤ) - (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b) =
      oneSubAB := by
    unfold oneSubAB; ring
  rw [hsub] at h2
  calc oneSubAB * (polyP * polyQ)
      = polyP * oneSubAB * polyQ := by ring
    _ = 1 - commPoly codeC := h2.symm

lemma commHom_coeff_nonneg {F : MonoidAlgebra ℤ (FreeMonoid Letter)}
    (hF : ∀ m, 0 ≤ F.coeff m) (d : Letter →₀ ℕ) :
    0 ≤ (commHom F).coeff d := by
  have hsum_coeff : ∀ (s : Finset (FreeMonoid Letter))
      (g : FreeMonoid Letter → MonoidAlgebra ℤ (FreeMonoid Letter)) (m : FreeMonoid Letter),
      (∑ x ∈ s, g x).coeff m = ∑ x ∈ s, (g x).coeff m := by
    intro s g m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hFsum : F = ∑ m ∈ F.coeff.support, MonoidAlgebra.single m (F.coeff m) := by
    classical
    ext m
    rw [hsum_coeff]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ F.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm.symm]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hm
      · intro b hb
        have hbm : m ≠ b := fun h => hm (h ▸ hb)
        simp [hbm]
  rw [hFsum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  have hm : m = FreeMonoid.ofList (FreeMonoid.toList m) := (FreeMonoid.ofList_toList m).symm
  rw [hm, commHom_single, ← monomial_abDeg_eq, MvPolynomial.coeff_monomial]
  split_ifs
  · exact hF _
  · exact le_refl 0

lemma oneSubAB_ne_zero : oneSubAB ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h
  simp [oneSubAB] at hc

/-! ## Explicit coefficient grids for `polyP`, `polyQ`, `polyP * polyQ`, `polyQPos` -/

/-- Construct a bivariate polynomial in `ℤ[a, b]` from a coefficient function on `[0, N) × [0, N)`. -/
noncomputable def toMv (f : ℕ → ℕ → ℤ) (N : ℕ) : MvPolynomial Letter ℤ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, MvPolynomial.monomial (abDeg i j) (f i j)

lemma toMv_coeff (f : ℕ → ℕ → ℤ) (N i j : ℕ) :
    (toMv f N).coeff (abDeg i j) = if i < N ∧ j < N then f i j else 0 := by
  unfold toMv
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, abDeg_inj]
  by_cases hi : i < N
  · rw [Finset.sum_eq_single i]
    · by_cases hj : j < N
      · rw [Finset.sum_eq_single j]
        · simp [hi, hj]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [Finset.sum_eq_zero]
        · simp [hj]
        · intro b hb
          have hne : j ≠ b := fun h => hj (h ▸ Finset.mem_range.mp hb)
          simp [hne]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro a ha
      have hne : i ≠ a := fun h => hi (h ▸ Finset.mem_range.mp ha)
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hne]

/-- Bivariate polynomial convolution of two coefficient functions supported in `[0, N)` and `[0, M)`. -/
def biMul (f g : ℕ → ℕ → ℤ) (N M : ℕ) (i j : ℕ) : ℤ :=
  ∑ i₁ ∈ Finset.range N, ∑ j₁ ∈ Finset.range N,
    if i₁ ≤ i ∧ j₁ ≤ j ∧ i - i₁ < M ∧ j - j₁ < M then f i₁ j₁ * g (i - i₁) (j - j₁) else 0

lemma toMv_mul (f g : ℕ → ℕ → ℤ) (N M : ℕ) :
    toMv f N * toMv g M = toMv (biMul f g N M) (N + M) := by
  ext m
  rw [finsupp_eq_abDeg m]
  set i := m Letter.a
  set j := m Letter.b
  rw [toMv_coeff]
  unfold toMv
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ i₁ ∈ Finset.range N, ∀ j₁ ∈ Finset.range N,
      (∑ i₂ ∈ Finset.range M, ∑ j₂ ∈ Finset.range M,
        (MvPolynomial.monomial (abDeg i₁ j₁) (f i₁ j₁) *
         MvPolynomial.monomial (abDeg i₂ j₂) (g i₂ j₂)).coeff (abDeg i j)) =
      if i₁ ≤ i ∧ j₁ ≤ j ∧ i - i₁ < M ∧ j - j₁ < M then f i₁ j₁ * g (i - i₁) (j - j₁) else 0 := by
    intro i₁ _ j₁ _
    simp only [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, abDeg_add, abDeg_inj]
    by_cases hcond : i₁ ≤ i ∧ j₁ ≤ j ∧ i - i₁ < M ∧ j - j₁ < M
    · rcases hcond with ⟨hi1, hj1, hi2, hj2⟩
      rw [Finset.sum_eq_single (i - i₁)]
      · rw [Finset.sum_eq_single (j - j₁)]
        · have h1 : i₁ + (i - i₁) = i := by omega
          have h2 : j₁ + (j - j₁) = j := by omega
          simp [h1, h2, hi1, hj1, hi2, hj2]
        · intro b _ hb
          have hne : j ≠ j₁ + b := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr hj2) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : i ≠ i₁ + a := by omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr hi2) h
    · simp only [hcond, ite_false]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at ha hb
      have hne : ¬ (i = i₁ + a ∧ j = j₁ + b) := by
        rintro ⟨h1, h2⟩
        apply hcond
        refine ⟨by omega, by omega, by omega, by omega⟩
      simp [hne]
  have hL :
      ∑ x ∈ Finset.range N, ∑ x_1 ∈ Finset.range N,
        ∑ x_2 ∈ Finset.range M, ∑ x_3 ∈ Finset.range M,
          (MvPolynomial.monomial (abDeg x x_1) (f x x_1) *
           MvPolynomial.monomial (abDeg x_2 x_3) (g x_2 x_3)).coeff (abDeg i j) =
      biMul f g N M i j := by
    unfold biMul
    refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun j₁ hj₁ => hterm i₁ hi₁ j₁ hj₁
  rw [hL]
  by_cases hlt : i < N + M ∧ j < N + M
  · simp [hlt]
  · simp only [hlt, ite_false]
    unfold biMul
    refine Finset.sum_eq_zero fun i₁ hi₁ => Finset.sum_eq_zero fun j₁ hj₁ => ?_
    rw [Finset.mem_range] at hi₁ hj₁
    have hnot : ¬ (i₁ ≤ i ∧ j₁ ≤ j ∧ i - i₁ < M ∧ j - j₁ < M) := by omega
    simp [hnot]

/-- Explicit coefficient function for `polyP` (Section 6). -/
def pCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 1, 1 => 1 | 2, 1 => 1 | 4, 1 => 1
  | 0, 2 => 1 | 1, 2 => 1 | 3, 2 => 1 | 5, 2 => 1 | 6, 2 => 1
  | 2, 3 => 1 | 3, 3 => 2 | 7, 3 => 1
  | 1, 4 => 1 | 2, 4 => 1 | 6, 4 => 1
  | 3, 5 => 1
  | _, _ => 0

/-- Explicit coefficient function for `polyQ` (Section 6). -/
def qCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 0 => 1
  | 0, 1 => 1 | 1, 1 => 1
  | 1, 3 => -1
  | 2, 4 => 1 | 3, 4 => 2
  | 1, 5 => 1 | 2, 5 => 2 | 3, 5 => 3 | 4, 5 => 2 | 5, 5 => 1
  | 1, 6 => 1 | 2, 6 => 1
  | _, _ => 0

/-- Explicit coefficient function for `1 + ab(a + b - 1) = 1 - ab + a^2 b + a b^2`. -/
def qMulCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 1, 1 => -1
  | 2, 1 => 1
  | 1, 2 => 1
  | _, _ => 0

lemma toMv_eq_explicit (f : ℕ → ℕ → ℤ) (N : ℕ) :
    toMv f N = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      MvPolynomial.C (f i j) * (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j) := by
  unfold toMv
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => monomial_abDeg_eq i j (f i j)

lemma polyP_eq_toMv : polyP = toMv pCoeff 11 := by
  rw [polyP, commPoly, setP_eq_toFinset, List.sum_toFinset _ listP_nodup, toMv_eq_explicit]
  simp only [listP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pCoeff, map_zero, zero_mul,
    map_one, one_mul, map_ofNat, pow_zero, pow_one, zero_add]
  norm_num [List.count]
  ring

lemma polyQ_eq_toMv : polyQ = toMv qCoeff 11 := by
  rw [polyQ, commPoly, commPoly, setU_eq_toFinset, setH_eq_toFinset,
    List.sum_toFinset _ listU_nodup, List.sum_toFinset _ listH_nodup, toMv_eq_explicit]
  simp only [listU, listH, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, qCoeff, map_zero, zero_mul,
    map_one, one_mul, map_neg, map_ofNat, pow_zero, pow_one, zero_add]
  norm_num [List.count]
  ring

lemma polyQMul_eq_toMv :
    (1 + MvPolynomial.X Letter.a * MvPolynomial.X Letter.b *
      (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1)) = toMv qMulCoeff 3 := by
  rw [toMv_eq_explicit]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, qMulCoeff,
    map_zero, zero_mul, map_one, one_mul, map_neg, pow_zero, pow_one, zero_add]
  ring

lemma polyP_mul_polyQ_eq_toMv : polyP * polyQ = toMv (biMul pCoeff qCoeff 11 11) 22 := by
  rw [polyP_eq_toMv, polyQ_eq_toMv, toMv_mul]

lemma polyQPos_eq_toMv : polyQPos = toMv (biMul qMulCoeff qCoeff 3 11) 14 := by
  unfold polyQPos
  rw [polyQMul_eq_toMv, polyQ_eq_toMv, toMv_mul]

/-- **Section 5**: `(polyP * polyQ).coeff (abDeg 5 4) = -1`. -/
theorem pq_coeff_5_4 : (polyP * polyQ).coeff (abDeg 5 4) = -1 := by
  rw [polyP_mul_polyQ_eq_toMv, toMv_coeff]
  decide

/-- **Section 5**: Every coefficient of `polyP * polyQ` other than `(5, 4)` is nonnegative. -/
theorem pq_coeff_nonneg_of_ne (m : Letter →₀ ℕ) (hne : m ≠ abDeg 5 4) :
    0 ≤ (polyP * polyQ).coeff m := by
  rw [finsupp_eq_abDeg m] at hne ⊢
  rw [polyP_mul_polyQ_eq_toMv, toMv_coeff]
  by_cases hlt : m Letter.a < 22 ∧ m Letter.b < 22
  · simp only [hlt]
    have hpair : ¬ (m Letter.a = 5 ∧ m Letter.b = 4) := fun h => hne (abDeg_inj.mpr h)
    have hcheck :
        ∀ i ∈ List.range 22, ∀ j ∈ List.range 22,
          (i == 5 && j == 4) || decide (0 ≤ biMul pCoeff qCoeff 11 11 i j) = true := by
      decide
    have h1 := hcheck (m Letter.a) (List.mem_range.mpr hlt.1) (m Letter.b) (List.mem_range.mpr hlt.2)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with h54 | hge
    · exact absurd h54 hpair
    · exact hge
  · simp [hlt]

/-- Total degree of `polyP` is `10`. -/
theorem polyP_totalDegree : polyP.totalDegree = 10 := by
  apply le_antisymm
  · unfold MvPolynomial.totalDegree
    rw [Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, finsupp_eq_abDeg m, polyP_eq_toMv, toMv_coeff] at hm
    rw [finsupp_eq_abDeg m, abDeg_sum]
    by_cases hlt : m Letter.a < 11 ∧ m Letter.b < 11
    · simp only [hlt] at hm
      have hcheck :
          ∀ i ∈ List.range 11, ∀ j ∈ List.range 11,
            decide (i + j ≤ 10) || decide (pCoeff i j = 0) = true := by decide
      have h1 := hcheck (m Letter.a) (List.mem_range.mpr hlt.1) (m Letter.b) (List.mem_range.mpr hlt.2)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with hle | h0
      · exact hle
      · exact absurd h0 hm
    · simp [hlt] at hm
  · have hmem : abDeg 7 3 ∈ polyP.support := by
      rw [MvPolynomial.mem_support_iff, polyP_eq_toMv, toMv_coeff]
      decide
    have hle := MvPolynomial.le_totalDegree hmem
    rwa [abDeg_sum] at hle

/-- Total degree of `polyQ` is `10`. -/
theorem polyQ_totalDegree : polyQ.totalDegree = 10 := by
  apply le_antisymm
  · unfold MvPolynomial.totalDegree
    rw [Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, finsupp_eq_abDeg m, polyQ_eq_toMv, toMv_coeff] at hm
    rw [finsupp_eq_abDeg m, abDeg_sum]
    by_cases hlt : m Letter.a < 11 ∧ m Letter.b < 11
    · simp only [hlt] at hm
      have hcheck :
          ∀ i ∈ List.range 11, ∀ j ∈ List.range 11,
            decide (i + j ≤ 10) || decide (qCoeff i j = 0) = true := by decide
      have h1 := hcheck (m Letter.a) (List.mem_range.mpr hlt.1) (m Letter.b) (List.mem_range.mpr hlt.2)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with hle | h0
      · exact hle
      · exact absurd h0 hm
    · simp [hlt] at hm
  · have hmem : abDeg 5 5 ∈ polyQ.support := by
      rw [MvPolynomial.mem_support_iff, polyQ_eq_toMv, toMv_coeff]
      decide
    have hle := MvPolynomial.le_totalDegree hmem
    rwa [abDeg_sum] at hle

lemma pq_totalDegree_le_20 : (polyP * polyQ).totalDegree ≤ 20 := by
  calc (polyP * polyQ).totalDegree
      ≤ polyP.totalDegree + polyQ.totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = 20 := by rw [polyP_totalDegree, polyQ_totalDegree]

lemma polyP_coeff_zero : polyP.coeff 0 = 1 := by
  have h0 : (0 : Letter →₀ ℕ) = abDeg 0 0 := by ext x; cases x <;> simp [abDeg_apply_a, abDeg_apply_b]
  rw [h0, polyP_eq_toMv, toMv_coeff]; decide

lemma polyQ_coeff_zero : polyQ.coeff 0 = 1 := by
  have h0 : (0 : Letter →₀ ℕ) = abDeg 0 0 := by ext x; cases x <;> simp [abDeg_apply_a, abDeg_apply_b]
  rw [h0, polyQ_eq_toMv, toMv_coeff]; decide

lemma polyP_not_associated_polyQ : ¬ Associated polyP polyQ := by
  rintro ⟨u, hu⟩
  have hdeg_u : (u : MvPolynomial Letter ℤ).totalDegree = 0 := by
    have h1 : (u : MvPolynomial Letter ℤ) * ((u⁻¹ : (MvPolynomial Letter ℤ)ˣ) : MvPolynomial Letter ℤ) = 1 :=
      u.mul_inv
    have hu0 : (u : MvPolynomial Letter ℤ) ≠ 0 := u.isUnit.ne_zero
    have hv0 : ((u⁻¹ : (MvPolynomial Letter ℤ)ˣ) : MvPolynomial Letter ℤ) ≠ 0 := u⁻¹.isUnit.ne_zero
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0
    rw [h1, MvPolynomial.totalDegree_one] at hsum
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg_u
  have hcoeff1 := congrArg (fun p : MvPolynomial Letter ℤ => p.coeff (abDeg 1 0)) hu
  rw [hdeg_u, mul_comm, MvPolynomial.coeff_C_mul] at hcoeff1
  have hp10 : polyP.coeff (abDeg 1 0) = 0 := by rw [polyP_eq_toMv, toMv_coeff]; decide
  have hq10 : polyQ.coeff (abDeg 1 0) = 1 := by rw [polyQ_eq_toMv, toMv_coeff]; decide
  rw [hp10, hq10, mul_zero] at hcoeff1
  omega

/-- **Section 7 (positive factorization)**: `codeC` admits no positive factorization in `ℤ⟨a, b⟩`. -/
theorem codeC_no_positive_factorization : ¬ HasPositiveFactorization codeC := by
  rintro ⟨P', Q', hP', hQ', hfac⟩
  have hcomm := congrArg commHom hfac
  simp only [map_sub, map_one, map_mul, commHom_ncPoly, commHom_ncA] at hcomm
  have hsub : (1 : MvPolynomial Letter ℤ) - (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b) =
      oneSubAB := by
    unfold oneSubAB; ring
  rw [hsub] at hcomm
  have heq : oneSubAB * (polyP * polyQ) = oneSubAB * (commHom P' * commHom Q') := by
    rw [oneSubAB_mul_polyP_polyQ, hcomm]
    ring
  have hcancel : polyP * polyQ = commHom P' * commHom Q' :=
    mul_left_cancel₀ oneSubAB_ne_zero heq
  have hnonneg : 0 ≤ (commHom P' * commHom Q').coeff (abDeg 5 4) := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_nonneg fun p _ =>
      mul_nonneg (commHom_coeff_nonneg hP' p.1) (commHom_coeff_nonneg hQ' p.2)
  rw [← hcancel, pq_coeff_5_4] at hnonneg
  omega

/-! ## Section 6: Letter probabilities -/

lemma polyQPos_coeff_nonneg (m : Letter →₀ ℕ) : 0 ≤ polyQPos.coeff m := by
  rw [finsupp_eq_abDeg m, polyQPos_eq_toMv, toMv_coeff]
  by_cases hlt : m Letter.a < 14 ∧ m Letter.b < 14
  · simp only [hlt]
    have hcheck :
        ∀ i ∈ List.range 14, ∀ j ∈ List.range 14,
          decide (0 ≤ biMul qMulCoeff qCoeff 3 11 i j) = true := by decide
    exact of_decide_eq_true (hcheck _ (List.mem_range.mpr hlt.1) _ (List.mem_range.mpr hlt.2))
  · simp [hlt]

lemma aeval_pderiv_X_pow {R : Type} [CommRing R] (a b : R) (i j : ℕ) :
    a * MvPolynomial.aeval (abEval a b)
        (MvPolynomial.pderiv Letter.a (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j :
          MvPolynomial Letter ℤ)) +
    b * MvPolynomial.aeval (abEval a b)
        (MvPolynomial.pderiv Letter.b (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j :
          MvPolynomial Letter ℤ)) =
      ((i + j : ℕ) : R) * a ^ i * b ^ j := by
  have ha : MvPolynomial.pderiv Letter.a
      (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j : MvPolynomial Letter ℤ) =
      (i : MvPolynomial Letter ℤ) * MvPolynomial.X Letter.a ^ (i - 1) * MvPolynomial.X Letter.b ^ j := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (show Letter.b ≠ Letter.a by decide)]
    simp [smul_eq_mul, mul_comm]
  have hb : MvPolynomial.pderiv Letter.b
      (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j : MvPolynomial Letter ℤ) =
      (j : MvPolynomial Letter ℤ) * MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ (j - 1) := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (show Letter.a ≠ Letter.b by decide)]
    simp [smul_eq_mul, mul_comm, mul_assoc]
  rw [ha, hb]
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, abEval]
  have h1 : a * ((i : R) * a ^ (i - 1) * b ^ j) = (i : R) * a ^ i * b ^ j := by
    cases i with
    | zero => simp
    | succ i => simp [pow_succ]; ring
  have h2 : b * ((j : R) * a ^ i * b ^ (j - 1)) = (j : R) * a ^ i * b ^ j := by
    cases j with
    | zero => simp
    | succ j => simp [pow_succ]; ring
  rw [h1, h2, Nat.cast_add]
  ring

/-- **Section 6 (letter probabilities)**: mean length identity and nonnegative `q` on `a + b = 1`. -/
theorem section_6_letter_probabilities_proof :
    (∀ (R : Type) [CommRing R] (a b : R), a + b = 1 →
      (∑ w ∈ codeC, (w.length : R) * a ^ (w.count Letter.a) * b ^ (w.count Letter.b) =
        a * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (commPoly codeC)) +
        b * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (commPoly codeC))) ∧
      (a * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (commPoly codeC)) +
        b * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (commPoly codeC)) =
        MvPolynomial.aeval (abEval a b) (polyP * polyQ))) ∧
    (∀ m : Letter →₀ ℕ, 0 ≤ polyQPos.coeff m) ∧
    (∀ (R : Type) [CommRing R] (a b : R), a + b = 1 →
      MvPolynomial.aeval (abEval a b) polyQPos = MvPolynomial.aeval (abEval a b) polyQ) := by
  refine ⟨?_, polyQPos_coeff_nonneg, ?_⟩
  · intro R _ a b hab
    constructor
    · unfold commPoly
      simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [word_length_eq_count_add w, aeval_pderiv_X_pow]
    · have hC : commPoly codeC = 1 + (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1) * (polyP * polyQ) := by
        have h := oneSubAB_mul_polyP_polyQ
        unfold oneSubAB at h
        have h1 : commPoly codeC = 1 - (1 - MvPolynomial.X Letter.a - MvPolynomial.X Letter.b) * (polyP * polyQ) := by
          rw [h]; ring
        rw [h1]; ring
      rw [hC]
      have hpa : MvPolynomial.pderiv Letter.a
          (1 + (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1) * (polyP * polyQ)) =
          polyP * polyQ + (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1) *
            MvPolynomial.pderiv Letter.a (polyP * polyQ) := by
        rw [map_add, MvPolynomial.pderiv_one, zero_add, Derivation.leibniz]
        simp [smul_eq_mul, add_comm]
      have hpb : MvPolynomial.pderiv Letter.b
          (1 + (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1) * (polyP * polyQ)) =
          polyP * polyQ + (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1) *
            MvPolynomial.pderiv Letter.b (polyP * polyQ) := by
        rw [map_add, MvPolynomial.pderiv_one, zero_add, Derivation.leibniz]
        simp [smul_eq_mul, add_comm]
      rw [hpa, hpb]
      simp only [map_add, map_sub, map_mul, map_one, MvPolynomial.aeval_X, abEval]
      have h0 : a + b - 1 = 0 := sub_eq_zero.mpr hab
      rw [h0]
      calc a * (MvPolynomial.aeval (abEval a b) polyP * MvPolynomial.aeval (abEval a b) polyQ +
              0 * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (polyP * polyQ))) +
            b * (MvPolynomial.aeval (abEval a b) polyP * MvPolynomial.aeval (abEval a b) polyQ +
              0 * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (polyP * polyQ)))
          = (a + b) * (MvPolynomial.aeval (abEval a b) polyP * MvPolynomial.aeval (abEval a b) polyQ) := by ring
        _ = MvPolynomial.aeval (abEval a b) polyP * MvPolynomial.aeval (abEval a b) polyQ := by rw [hab, one_mul]
  · intro R _ a b hab
    unfold polyQPos
    simp only [map_mul, map_add, map_sub, map_one, MvPolynomial.aeval_X, abEval]
    have h0 : a + b - 1 = 0 := sub_eq_zero.mpr hab
    rw [h0]
    ring

/-! ## Theorem 2: Irreducibility of `polyP` and `polyQ` in `ℤ[a, b]` via `𝔽₇[t]` -/

/-- Specialization homomorphism `ℤ[a, b] →+* 𝔽₇[t]` sending `a ↦ t` and `b ↦ t + 1`. -/
noncomputable def phi7 : MvPolynomial Letter ℤ →+* Polynomial (ZMod 7) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom (ZMod 7)))
    (fun | Letter.a => Polynomial.X | Letter.b => Polynomial.X + 1)

/-- Convert a list of coefficients (increasing powers of `t`) to a polynomial over `ZMod 7`. -/
noncomputable def polyOfList : List (ZMod 7) → Polynomial (ZMod 7)
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

lemma polyOfList_coeff (L : List (ZMod 7)) (k : ℕ) :
    (polyOfList L).coeff k = L.getD k 0 := by
  induction L generalizing k with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyOfList]
    | succ k => simp [polyOfList, ih]

/-- List addition, subtraction, scaling, multiplication, powers, and 7th power in `𝔽₇[t]`. -/
def lAdd : List (ZMod 7) → List (ZMod 7) → List (ZMod 7)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: lAdd xs ys

def lSub : List (ZMod 7) → List (ZMod 7) → List (ZMod 7)
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: lSub xs ys

def lScale (c : ZMod 7) (xs : List (ZMod 7)) : List (ZMod 7) :=
  xs.map (c * ·)

def lMul : List (ZMod 7) → List (ZMod 7) → List (ZMod 7)
  | [], _ => []
  | x :: xs, ys => lAdd (lScale x ys) (0 :: lMul xs ys)

def lPow (xs : List (ZMod 7)) : ℕ → List (ZMod 7)
  | 0 => [1]
  | n + 1 => lMul (lPow xs n) xs

def lPow7 : List (ZMod 7) → List (ZMod 7)
  | [] => []
  | [x] => [x]
  | x :: xs => x :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: lPow7 xs

def lTrim (xs : List (ZMod 7)) : List (ZMod 7) :=
  (xs.reverse.dropWhile (· == 0)).reverse

lemma polyOfList_lAdd (xs ys : List (ZMod 7)) :
    polyOfList (lAdd xs ys) = polyOfList xs + polyOfList ys := by
  induction xs generalizing ys with
  | nil => simp [lAdd, polyOfList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd, polyOfList]
    | cons y ys =>
      simp only [lAdd, polyOfList, ih, map_add]
      ring

lemma polyOfList_lSub (xs ys : List (ZMod 7)) :
    polyOfList (lSub xs ys) = polyOfList xs - polyOfList ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [lSub, polyOfList]
    | cons y ys ihy =>
      simp only [lSub, List.map_cons, polyOfList, map_neg] at ihy ⊢
      rw [zero_sub] at ihy ⊢
      rw [ihy]
      ring
  | cons x xs ih =>
    cases ys with
    | nil => simp [lSub, polyOfList]
    | cons y ys =>
      simp only [lSub, polyOfList, ih, map_sub]
      ring

lemma polyOfList_lScale (c : ZMod 7) (xs : List (ZMod 7)) :
    polyOfList (lScale c xs) = Polynomial.C c * polyOfList xs := by
  induction xs with
  | nil => simp [lScale, polyOfList]
  | cons x xs ih =>
    rw [lScale, List.map_cons, polyOfList, ← lScale, ih, polyOfList, map_mul]
    ring

lemma polyOfList_lMul (xs ys : List (ZMod 7)) :
    polyOfList (lMul xs ys) = polyOfList xs * polyOfList ys := by
  induction xs with
  | nil => simp [lMul, polyOfList]
  | cons x xs ih =>
    simp only [lMul, polyOfList_lAdd, polyOfList_lScale, polyOfList, ih, map_zero, zero_add]
    ring

lemma polyOfList_lPow (xs : List (ZMod 7)) (n : ℕ) :
    polyOfList (lPow xs n) = (polyOfList xs) ^ n := by
  induction n with
  | zero => simp [lPow, polyOfList]
  | succ n ih => simp [lPow, polyOfList_lMul, ih, pow_succ]

lemma polyOfList_lPow7 (xs : List (ZMod 7)) :
    polyOfList (lPow7 xs) = (polyOfList xs) ^ 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  induction xs with
  | nil => simp [lPow7, polyOfList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [lPow7, polyOfList, mul_zero, add_zero, ← Polynomial.C_pow]
      rw [ZMod.pow_card x]
    | cons y ys =>
      change Polynomial.C x + Polynomial.X * (Polynomial.C 0 + Polynomial.X * (Polynomial.C 0 +
        Polynomial.X * (Polynomial.C 0 + Polynomial.X * (Polynomial.C 0 + Polynomial.X *
        (Polynomial.C 0 + Polynomial.X * (Polynomial.C 0 + Polynomial.X * polyOfList (lPow7 (y :: ys)))))))) =
        (Polynomial.C x + Polynomial.X * polyOfList (y :: ys)) ^ 7
      rw [add_pow_char (R := Polynomial (ZMod 7)), ← Polynomial.C_pow, ZMod.pow_card x,
        mul_pow, ih]
      simp only [map_zero, zero_add]
      ring

lemma polyOfList_eq_of_lTrim {xs ys : List (ZMod 7)} (h : lTrim xs = lTrim ys) :
    polyOfList xs = polyOfList ys := by
  have htrim : ∀ zs : List (ZMod 7), polyOfList (lTrim zs) = polyOfList zs := by
    intro zs
    have hdrop : ∀ ws : List (ZMod 7), polyOfList (ws.dropWhile (· == 0)).reverse = polyOfList ws.reverse := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        by_cases hw : w = 0
        · subst hw
          simp only [List.dropWhile_cons, beq_self_eq_true, ite_true, ih, List.reverse_cons]
          have happ : ∀ u : List (ZMod 7), polyOfList (u ++ [0]) = polyOfList u := by
            intro u
            induction u with
            | nil => simp [polyOfList]
            | cons a as iha => simp [polyOfList, iha]
          exact (happ ws.reverse).symm
        · have hbeq : (w == (0 : ZMod 7)) = false := beq_false_of_ne hw
          simp [hbeq]
    unfold lTrim
    rw [hdrop zs.reverse, List.reverse_reverse]
  rw [← htrim xs, ← htrim ys, h]

lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    ((List.range N).map g).sum = ∑ i ∈ Finset.range N, g i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

/-- Computable specialization `phi7 (toMv f N)` as a coefficient list over `ZMod 7`. -/
def evalPhi7List (f : ℕ → ℕ → ℤ) (N : ℕ) : List (ZMod 7) :=
  (List.range N).foldl (fun acc i =>
    (List.range N).foldl (fun acc2 j =>
      let c : ZMod 7 := (f i j : ZMod 7)
      if c = 0 then acc2
      else lAdd acc2 (lScale c (lMul (lPow [0, 1] i) (lPow [1, 1] j)))) acc) []

lemma polyOfList_evalPhi7List (f : ℕ → ℕ → ℤ) (N : ℕ) :
    polyOfList (evalPhi7List f N) = phi7 (toMv f N) := by
  have hinner : ∀ (i : ℕ) (acc : List (ZMod 7)),
      polyOfList ((List.range N).foldl (fun acc2 j =>
        let c : ZMod 7 := (f i j : ZMod 7)
        if c = 0 then acc2
        else lAdd acc2 (lScale c (lMul (lPow [0, 1] i) (lPow [1, 1] j)))) acc) =
      polyOfList acc + ∑ j ∈ Finset.range N,
        phi7 (MvPolynomial.C (f i j) * (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j)) := by
    intro i acc
    have hstep : ∀ (L : List ℕ) (init : List (ZMod 7)),
        polyOfList (L.foldl (fun acc2 j =>
          let c : ZMod 7 := (f i j : ZMod 7)
          if c = 0 then acc2
          else lAdd acc2 (lScale c (lMul (lPow [0, 1] i) (lPow [1, 1] j)))) init) =
        polyOfList init + (L.map fun j =>
          phi7 (MvPolynomial.C (f i j) * (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j))).sum := by
      intro L init
      induction L generalizing init with
      | nil => simp
      | cons j js ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hterm : phi7 (MvPolynomial.C (f i j) * (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j)) =
            Polynomial.C (f i j : ZMod 7) * (Polynomial.X ^ i * (Polynomial.X + 1) ^ j) := by
          rw [map_mul, map_mul, map_pow, map_pow]
          unfold phi7
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
          simp
        by_cases hc : (f i j : ZMod 7) = 0
        · simp only [hc, ite_true, ih, hterm, map_zero, zero_mul, zero_add]
        · simp only [hc, ite_false, ih, polyOfList_lAdd, polyOfList_lScale, polyOfList_lMul,
            polyOfList_lPow, hterm]
          have hX : polyOfList [0, 1] = Polynomial.X := by simp [polyOfList]
          have hX1 : polyOfList [1, 1] = Polynomial.X + 1 := by
            simp only [polyOfList, map_one, mul_zero, add_zero, mul_one]; ring
          rw [hX, hX1]
          ring
    rw [hstep (List.range N) acc, list_sum_map_range]
  have houter : ∀ (L : List ℕ) (init : List (ZMod 7)),
      polyOfList (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc2 j =>
          let c : ZMod 7 := (f i j : ZMod 7)
          if c = 0 then acc2
          else lAdd acc2 (lScale c (lMul (lPow [0, 1] i) (lPow [1, 1] j)))) acc) init) =
      polyOfList init + (L.map fun i => ∑ j ∈ Finset.range N,
        phi7 (MvPolynomial.C (f i j) * (MvPolynomial.X Letter.a ^ i * MvPolynomial.X Letter.b ^ j))).sum := by
    intro L init
    induction L generalizing init with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hinner]
      ring
  unfold evalPhi7List
  rw [houter (List.range N) [], polyOfList, zero_add, list_sum_map_range,
    toMv_eq_explicit, map_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [map_sum]

/-- In `𝔽₇[t]`, any irreducible polynomial `r` of degree `d` divides `X ^ (7 ^ d) - X`. -/
lemma irred_dvd_X_pow_card_sub_X {r : Polynomial (ZMod 7)} (hr : Irreducible r) :
    r ∣ Polynomial.X ^ (7 ^ r.natDegree) - Polynomial.X := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Irreducible r) := ⟨hr⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  let pb := AdjoinRoot.powerBasis hr0
  have : Module.Finite (ZMod 7) (AdjoinRoot r) := Module.Finite.of_basis pb.basis
  have hfinrank : Module.finrank (ZMod 7) (AdjoinRoot r) = r.natDegree := by
    rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
    rfl
  let _ : Fintype (AdjoinRoot r) := Module.fintypeOfFintype pb.basis
  have hcard : Fintype.card (AdjoinRoot r) = 7 ^ r.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card 7, hfinrank]
  have hpow : (AdjoinRoot.root r) ^ (7 ^ r.natDegree) = AdjoinRoot.root r := by
    rw [← hcard]
    exact FiniteField.pow_card (AdjoinRoot.root r)
  have heval : Polynomial.aeval (AdjoinRoot.root r)
      (Polynomial.X ^ (7 ^ r.natDegree) - Polynomial.X : Polynomial (ZMod 7)) = 0 := by
    simp [hpow]
  have hmin := minpoly.dvd (ZMod 7) (AdjoinRoot.root r) heval
  rw [AdjoinRoot.minpoly_root hr0] at hmin
  exact (dvd_mul_right r (Polynomial.C r.leadingCoeff⁻¹)).trans hmin

/-- Degree-10 irreducibility certificate in `𝔽₇[t]` via Frobenius steps `i = 1..5`. -/
lemma irreducible_deg10_of_certs
    (f : List (ZMod 7))
    (hdeg : (polyOfList f).natDegree = 10)
    (rems quos us vs : Fin 5 → List (ZMod 7))
    (hstep0 : lTrim (lAdd (lMul (quos 0) f) (rems 0)) = lTrim (lPow7 [0, 1]))
    (hstep : ∀ i : Fin 4,
      lTrim (lAdd (lMul (quos i.succ) f) (rems i.succ)) = lTrim (lPow7 (rems i.castSucc)))
    (hbez : ∀ i : Fin 5,
      lTrim (lAdd (lMul (us i) f) (lMul (vs i) (lSub (rems i) [0, 1]))) = lTrim [1]) :
    Irreducible (polyOfList f) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set P := polyOfList f
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hPnu : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hrem_dvd : ∀ k : Fin 5, P ∣ Polynomial.X ^ (7 ^ (k.val + 1)) - polyOfList (rems k) := by
    intro k
    rcases k with ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 := polyOfList_eq_of_lTrim hstep0
      rw [polyOfList_lAdd, polyOfList_lMul, polyOfList_lPow7] at h0
      have hX : polyOfList [0, 1] = Polynomial.X := by simp [polyOfList]
      rw [hX] at h0
      refine ⟨polyOfList (quos 0), ?_⟩
      change Polynomial.X ^ 7 - polyOfList (rems 0) = P * polyOfList (quos 0)
      linear_combination -h0
    | succ k ih =>
      have hk4 : k < 4 := by omega
      have hprev := ih (by omega)
      have hs := polyOfList_eq_of_lTrim (hstep ⟨k, hk4⟩)
      rw [polyOfList_lAdd, polyOfList_lMul, polyOfList_lPow7] at hs
      have hsucc : (⟨k, hk4⟩ : Fin 4).succ = ⟨k + 1, hk⟩ := rfl
      have hcast : (⟨k, hk4⟩ : Fin 4).castSucc = ⟨k, by omega⟩ := rfl
      rw [hsucc, hcast] at hs
      rcases hprev with ⟨w, hw⟩
      have hpow7 : (Polynomial.X ^ (7 ^ (k + 1)) - polyOfList (rems ⟨k, by omega⟩)) ^ 7 =
          Polynomial.X ^ (7 ^ (k + 2)) - (polyOfList (rems ⟨k, by omega⟩)) ^ 7 := by
        rw [sub_eq_add_neg, add_pow_char (R := Polynomial (ZMod 7)), ← pow_mul, ← pow_succ]
        have hodd : (-polyOfList (rems ⟨k, by omega⟩)) ^ 7 = -(polyOfList (rems ⟨k, by omega⟩) ^ 7) :=
          Odd.neg_pow (by decide : Odd 7) _
        rw [hodd, ← sub_eq_add_neg]
      rw [hw, mul_pow] at hpow7
      refine ⟨P ^ 6 * w ^ 7 + polyOfList (quos ⟨k + 1, hk⟩), ?_⟩
      have hP7 : P ^ 7 = P * P ^ 6 := by ring
      linear_combination hpow7.symm + hP7 * w ^ 7 - hs
  refine ⟨hPnu, fun a b hab => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨ha_nu, hb_nu⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hP0 hab
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hP0 hab
  have ha_pos : 0 < a.natDegree := by
    by_contra h0
    have ha_deg : a.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at ha_deg
    rcases ha_deg with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h => ha0 (by simp [h])
    exact ha_nu ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have hb_deg : b.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hb_deg
    rcases hb_deg with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h => hb0 (by simp [h])
    exact hb_nu ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hsum : a.natDegree + b.natDegree = 10 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  obtain ⟨g, hg_dvd, hg_nu, hg_le⟩ : ∃ g, g ∣ P ∧ ¬ IsUnit g ∧ g.natDegree ≤ 5 := by
    by_cases h : a.natDegree ≤ 5
    · exact ⟨a, ⟨b, hab⟩, ha_nu, h⟩
    · exact ⟨b, ⟨a, by rw [mul_comm]; exact hab⟩, hb_nu, by omega⟩
  have hg0 : g ≠ 0 := fun h0 => hP0 (zero_dvd_iff.mp (h0 ▸ hg_dvd))
  obtain ⟨r, hr_irred, hr_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg0
  have hr_dvd_P : r ∣ P := hr_dvd_g.trans hg_dvd
  have hr_pos : 1 ≤ r.natDegree := by
    by_contra h0
    have hdeg0 : r.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hdeg0
    rcases hdeg0 with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h => hr_irred.ne_zero (by simp [h])
    exact hr_irred.not_isUnit ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hr_le : r.natDegree ≤ 5 :=
    le_trans (Polynomial.natDegree_le_of_dvd hr_dvd_g hg0) hg_le
  let k : Fin 5 := ⟨r.natDegree - 1, by omega⟩
  have hk_eq : k.val + 1 = r.natDegree := by simp [k]; omega
  have hr_dvd_frob : r ∣ Polynomial.X ^ (7 ^ (k.val + 1)) - Polynomial.X := by
    rw [hk_eq]
    exact irred_dvd_X_pow_card_sub_X hr_irred
  have hr_dvd_rem : r ∣ Polynomial.X ^ (7 ^ (k.val + 1)) - polyOfList (rems k) :=
    hr_dvd_P.trans (hrem_dvd k)
  have hr_dvd_diff : r ∣ polyOfList (rems k) - Polynomial.X := by
    have hdiff : polyOfList (rems k) - Polynomial.X =
        (Polynomial.X ^ (7 ^ (k.val + 1)) - Polynomial.X) -
        (Polynomial.X ^ (7 ^ (k.val + 1)) - polyOfList (rems k)) := by ring
    rw [hdiff]
    exact dvd_sub hr_dvd_frob hr_dvd_rem
  have hbez_k := polyOfList_eq_of_lTrim (hbez k)
  rw [polyOfList_lAdd, polyOfList_lMul, polyOfList_lMul, polyOfList_lSub] at hbez_k
  have hX : polyOfList [0, 1] = Polynomial.X := by simp [polyOfList]
  have h1 : polyOfList [1] = (1 : Polynomial (ZMod 7)) := by simp [polyOfList]
  rw [hX, h1] at hbez_k
  have hr_dvd_one : r ∣ 1 := by
    rw [← hbez_k]
    exact dvd_add (dvd_mul_of_dvd_right hr_dvd_P _) (dvd_mul_of_dvd_right hr_dvd_diff _)
  exact hr_irred.not_isUnit (isUnit_of_dvd_one hr_dvd_one)

/-- Explicit coefficients of `p(t, t + 1) mod 7` and `q(t, t + 1) mod 7` (Section 6). -/
def p7List : List (ZMod 7) := [2, 5, 4, 5, 6, 4, 3, 6, 4, 0, 2]
def q7List : List (ZMod 7) := [2, 4, 0, 5, 4, 5, 5, 0, 3, 0, 1]

lemma phi7_polyP : phi7 polyP = polyOfList p7List := by
  rw [polyP_eq_toMv, ← polyOfList_evalPhi7List]
  exact polyOfList_eq_of_lTrim (by decide)

lemma phi7_polyQ : phi7 polyQ = polyOfList q7List := by
  rw [polyQ_eq_toMv, ← polyOfList_evalPhi7List]
  exact polyOfList_eq_of_lTrim (by decide)

lemma natDegree_polyOfList_eq_10 (L : List (ZMod 7))
    (hlen : L.length = 11) (hlead : L.getD 10 0 ≠ 0) :
    (polyOfList L).natDegree = 10 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [polyOfList_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rwa [polyOfList_coeff]

/-- Certified Frobenius/Bézout data for `p(t, t + 1) mod 7`. -/
def p7Rems : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => [0, 0, 0, 0, 0, 0, 0, 1]
  | ⟨1, _⟩ => [0, 4, 0, 2, 4, 0, 1, 4, 1]
  | ⟨2, _⟩ => [2, 4, 5, 1, 5, 2, 4, 4, 1]
  | ⟨3, _⟩ => [0, 1, 4, 1, 1, 1, 0, 6, 4, 6]
  | ⟨4, _⟩ => [1, 2, 4, 5, 1, 6, 1, 4, 5, 4]

def p7Quos : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [0, 5, 5, 1, 1, 3, 1, 5, 6, 5, 6, 2, 2, 5, 4, 6, 5, 5, 1, 0, 1, 0, 2, 0, 1, 3, 4, 1, 1, 0, 6, 6, 5, 2, 5, 3, 2, 6, 0, 4]
  | ⟨2, _⟩ => [6, 4, 0, 1, 2, 3, 2, 6, 4, 3, 5, 3, 5, 0, 5, 5, 0, 6, 4, 6, 3, 5, 0, 4, 1, 4, 4, 3, 0, 4, 2, 4, 6, 5, 0, 6, 1, 2, 6, 0, 2, 5, 3, 2, 6, 0, 4]
  | ⟨3, _⟩ => [1, 4, 0, 3, 0, 4, 1, 2, 3, 4, 0, 6, 1, 3, 3, 6, 4, 0, 6, 1, 2, 0, 4, 6, 5, 6, 3, 4, 2, 3, 6, 4, 4, 5, 0, 6, 1, 2, 6, 0, 2, 5, 3, 2, 6, 0, 4]
  | ⟨4, _⟩ => [3, 2, 1, 1, 2, 0, 6, 0, 6, 1, 2, 5, 5, 5, 6, 1, 1, 3, 1, 0, 2, 0, 4, 0, 6, 3, 1, 5, 2, 2, 3, 0, 6, 0, 5, 1, 3, 4, 2, 6, 4, 5, 4, 1, 4, 1, 4, 5, 2, 4, 5, 1, 0, 3]

def p7Us : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => [4, 0, 1, 6, 1, 0, 1]
  | ⟨1, _⟩ => [4, 2, 3, 3, 1, 4, 3, 4]
  | ⟨2, _⟩ => [1, 2, 0, 5, 4, 5, 3, 2]
  | ⟨3, _⟩ => [4, 4, 6, 0, 4, 5, 6, 2, 1]
  | ⟨4, _⟩ => [1, 0, 1, 3, 0, 0, 5, 1, 3]

def p7Vs : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => [6, 4, 2, 4, 1, 5, 3, 1, 0, 5]
  | ⟨1, _⟩ => [6, 1, 3, 3, 2, 4, 3, 6, 5, 6]
  | ⟨2, _⟩ => [3, 5, 6, 4, 4, 6, 6, 0, 3, 3]
  | ⟨3, _⟩ => [2, 4, 4, 4, 1, 5, 1, 6, 5, 2]
  | ⟨4, _⟩ => [6, 3, 2, 3, 6, 3, 3, 5, 4, 2]

/-- Certified Frobenius/Bézout data for `q(t, t + 1) mod 7`. -/
def q7Rems : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => [0, 0, 0, 0, 0, 0, 0, 1]
  | ⟨1, _⟩ => [0, 0, 3, 6, 3, 5, 5, 6, 4, 2]
  | ⟨2, _⟩ => [4, 0, 4, 0, 3, 4, 2, 0, 3, 3]
  | ⟨3, _⟩ => [0, 0, 6, 0, 0, 0, 5, 0, 5]
  | ⟨4, _⟩ => [6, 0, 4, 3, 6, 5, 3, 3, 0, 3]

def q7Quos : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [0, 0, 2, 0, 2, 6, 6, 3, 3, 3, 4, 1, 0, 2, 6, 3, 4, 3, 4, 2, 5, 2, 2, 2, 6, 1, 2, 1, 6, 6, 4, 2, 4, 6, 2, 4, 0, 4, 0, 1]
  | ⟨2, _⟩ => [5, 4, 4, 4, 2, 2, 0, 2, 0, 5, 5, 1, 0, 6, 2, 0, 5, 4, 4, 1, 2, 1, 4, 4, 3, 0, 1, 5, 6, 1, 4, 0, 6, 6, 5, 3, 0, 2, 6, 3, 0, 3, 0, 5, 3, 4, 5, 5, 4, 1, 0, 1, 0, 2]
  | ⟨3, _⟩ => [2, 3, 5, 6, 1, 6, 4, 3, 0, 5, 1, 2, 4, 2, 0, 2, 5, 4, 2, 4, 6, 6, 2, 3, 4, 6, 4, 4, 4, 1, 5, 6, 3, 5, 4, 3, 3, 4, 3, 1, 3, 2, 2, 4, 3, 6, 1, 4, 6, 5, 0, 5, 0, 3]
  | ⟨4, _⟩ => [4, 6, 0, 6, 4, 6, 6, 2, 1, 2, 1, 2, 5, 6, 4, 4, 4, 1, 3, 3, 1, 4, 3, 5, 4, 5, 5, 0, 2, 3, 2, 2, 3, 3, 5, 2, 2, 6, 3, 6, 2, 3, 6, 0, 6, 0, 5]

def q7Us : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => [4, 2, 5, 2, 0, 3, 6]
  | ⟨1, _⟩ => [4, 6, 0, 4, 0, 4, 6, 3]
  | ⟨2, _⟩ => [5, 0, 3, 1, 2, 3, 5, 0, 6]
  | ⟨3, _⟩ => [4, 2, 6, 1, 0, 2, 5, 6]
  | ⟨4, _⟩ => [3, 5, 5, 5, 3, 5, 0, 5]

def q7Vs : Fin 5 → List (ZMod 7)
  | ⟨0, _⟩ => [6, 4, 2, 6, 3, 0, 3, 3, 4, 1]
  | ⟨1, _⟩ => [0, 3, 2, 2, 2, 4, 5, 0, 2]
  | ⟨2, _⟩ => [3, 1, 1, 0, 2, 6, 3, 2, 2, 5]
  | ⟨3, _⟩ => [6, 0, 4, 5, 1, 1, 5, 0, 6, 3]
  | ⟨4, _⟩ => [5, 3, 5, 4, 6, 3, 2, 0, 3]

lemma irred_p7 : Irreducible (polyOfList p7List) :=
  irreducible_deg10_of_certs p7List
    (natDegree_polyOfList_eq_10 p7List rfl (by decide))
    p7Rems p7Quos p7Us p7Vs
    (by decide) (by decide) (by decide)

lemma irred_q7 : Irreducible (polyOfList q7List) :=
  irreducible_deg10_of_certs q7List
    (natDegree_polyOfList_eq_10 q7List rfl (by decide))
    q7Rems q7Quos q7Us q7Vs
    (by decide) (by decide) (by decide)

/-- Substitution `(a, b) ↦ (t, t + 1)` modulo `7` never increases total degree. -/
lemma phi7_natDegree_le (g : MvPolynomial Letter ℤ) :
    (phi7 g).natDegree ≤ g.totalDegree := by
  have hsum : phi7 g = ∑ m ∈ g.support, phi7 (MvPolynomial.monomial m (g.coeff m)) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (Polynomial.natDegree_sum_le g.support _).trans ?_
  change g.support.sup (fun m => (phi7 (MvPolynomial.monomial m (g.coeff m))).natDegree) ≤ g.totalDegree
  rw [Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  have hC : (phi7 (MvPolynomial.C (g.coeff m))).natDegree = 0 := by
    simp [phi7]
  have hprod : (m.prod fun x k => phi7 (MvPolynomial.X x ^ k)).natDegree ≤ m.sum (fun _ k => k) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have h1 : (Finset.univ : Finset Letter) = {Letter.a, Letter.b} := rfl
    rw [h1, Finset.prod_pair (by decide : Letter.a ≠ Letter.b),
      Finset.sum_pair (by decide : Letter.a ≠ Letter.b)]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have ha : (phi7 (MvPolynomial.X Letter.a ^ m Letter.a)).natDegree ≤ m Letter.a := by
      rw [map_pow]
      have hXa : phi7 (MvPolynomial.X Letter.a) = Polynomial.X := by simp [phi7]
      rw [hXa]
      exact Polynomial.natDegree_X_pow_le _
    have hb : (phi7 (MvPolynomial.X Letter.b ^ m Letter.b)).natDegree ≤ m Letter.b := by
      rw [map_pow]
      have hXb : phi7 (MvPolynomial.X Letter.b) = Polynomial.X + 1 := by simp [phi7]
      rw [hXb]
      have hX1 : ((Polynomial.X + 1 : Polynomial (ZMod 7))).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X_le])
      calc ((Polynomial.X + 1 : Polynomial (ZMod 7)) ^ m Letter.b).natDegree
          ≤ m Letter.b * ((Polynomial.X + 1 : Polynomial (ZMod 7))).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ m Letter.b * 1 := Nat.mul_le_mul_left _ hX1
        _ = m Letter.b := mul_one _
    exact Nat.add_le_add ha hb
  calc (phi7 (MvPolynomial.C (g.coeff m)) * m.prod fun x k => phi7 (MvPolynomial.X x ^ k)).natDegree
      ≤ (phi7 (MvPolynomial.C (g.coeff m))).natDegree +
        (m.prod fun x k => phi7 (MvPolynomial.X x ^ k)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + m.sum (fun _ k => k) := Nat.add_le_add (le_of_eq hC) hprod
    _ = m.sum (fun _ k => k) := zero_add _
    _ ≤ g.totalDegree := MvPolynomial.le_totalDegree hm

/-- Lifting irreducibility from `𝔽₇[t]` back to `ℤ[a, b]` (Section 6). -/
lemma irreducible_lift_phi7 {F : MvPolynomial Letter ℤ}
    (hdeg : F.totalDegree = 10)
    (hphi_deg : (phi7 F).natDegree = 10)
    (hphi_irred : Irreducible (phi7 F))
    (hconst : F.coeff 0 = 1) :
    Irreducible F := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hF0 : F ≠ 0 := by
    intro h0; rw [h0] at hconst; simp at hconst
  have hFnu : ¬ IsUnit F := by
    intro hu
    exact hphi_irred.not_isUnit (hu.map phi7)
  refine ⟨hFnu, fun g h hgh => ?_⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hF0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hF0 hgh
  have hphi_mul : phi7 F = phi7 g * phi7 h := by rw [hgh, map_mul]
  have hphi_g0 : phi7 g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hphi_mul; exact hphi_irred.ne_zero hphi_mul
  have hphi_h0 : phi7 h ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hphi_mul; exact hphi_irred.ne_zero hphi_mul
  have hdeg_sum : g.totalDegree + h.totalDegree = 10 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hg0 hh0, ← hgh, hdeg]
  have hphi_deg_sum : (phi7 g).natDegree + (phi7 h).natDegree = 10 := by
    rw [← Polynomial.natDegree_mul hphi_g0 hphi_h0, ← hphi_mul, hphi_deg]
  have hle_g := phi7_natDegree_le g
  have hle_h := phi7_natDegree_le h
  rcases hphi_irred.isUnit_or_isUnit hphi_mul with hgu | hhu
  · left
    have hphi_g_deg : (phi7 g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
    have hg_deg : g.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hg_deg
    have hcoeff0 : g.coeff 0 * h.coeff 0 = 1 := by
      have hmul : (MvPolynomial.C (g.coeff 0) * h).coeff 0 = g.coeff 0 * h.coeff 0 :=
        MvPolynomial.coeff_C_mul 0 (g.coeff 0) h
      rw [← hg_deg, ← hgh, hconst] at hmul
      exact hmul.symm
    have hc_unit : IsUnit (g.coeff 0) := isUnit_iff_exists_inv.mpr ⟨h.coeff 0, hcoeff0⟩
    rw [hg_deg]
    exact hc_unit.map MvPolynomial.C
  · right
    have hphi_h_deg : (phi7 h).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hhu
    have hh_deg : h.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hh_deg
    have hcoeff0 : h.coeff 0 * g.coeff 0 = 1 := by
      have hmul : (MvPolynomial.C (h.coeff 0) * g).coeff 0 = h.coeff 0 * g.coeff 0 :=
        MvPolynomial.coeff_C_mul 0 (h.coeff 0) g
      rw [← hh_deg, mul_comm, ← hgh, hconst] at hmul
      exact hmul.symm
    have hc_unit : IsUnit (h.coeff 0) := isUnit_iff_exists_inv.mpr ⟨g.coeff 0, hcoeff0⟩
    rw [hh_deg]
    exact hc_unit.map MvPolynomial.C

/-- **Theorem 2 (first factor)**: `polyP` is irreducible in `ℤ[a, b]`. -/
theorem polyP_irreducible : Irreducible polyP :=
  irreducible_lift_phi7 polyP_totalDegree
    (by rw [phi7_polyP]; exact natDegree_polyOfList_eq_10 p7List rfl (by decide))
    (by rw [phi7_polyP]; exact irred_p7)
    polyP_coeff_zero

/-- **Theorem 2 (second factor)**: `polyQ` is irreducible in `ℤ[a, b]`. -/
theorem polyQ_irreducible : Irreducible polyQ :=
  irreducible_lift_phi7 polyQ_totalDegree
    (by rw [phi7_polyQ]; exact natDegree_polyOfList_eq_10 q7List rfl (by decide))
    (by rw [phi7_polyQ]; exact irred_q7)
    polyQ_coeff_zero

end CommutativeEquivalenceCounterexample
