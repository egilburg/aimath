module

public import CommutativeEquivalenceCounterexample

@[expose] public section

set_option autoImplicit false

/-!
# Proved Comparator Endpoints for `CommutativeEquivalenceCounterexample`

This file proves all 10 declarations stated in `Challenge.lean` and listed in
`comparator.json`, with zero `sorry` and only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CommutativeEquivalenceCounterexamplePalomar

open CommutativeEquivalenceCounterexample

/-- **Theorem 1 (existential statement)**: There is a finite maximal code `C`
over `{a, b}` with no commutatively equivalent prefix set; it has `307` words,
the longest of length `21`. -/
theorem theorem_1_exists :
    ∃ C : Finset Word,
      IsMaximalCode (C : Set Word) ∧
      (¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent (C : Set Word) B) ∧
      C.card = 307 ∧
      (∀ w ∈ C, w.length ≤ 21) ∧
      (∃ w ∈ C, w.length = 21) :=
  ⟨codeC, codeC_isMaximalCode, codeC_no_comm_equiv_prefix, codeC_card,
   codeC_len_le, codeC_exists_len_21⟩

/-- **Theorem 1 (explicit construction from Sections 3–5)**: The noncommutative
polynomial `ncC = 1 + P(A - 1)Q` has coefficients in `{0, 1}`, its support
`codeC` is a finite maximal binary code of `307` words with maximum length `21`,
Kraft sum `1` (`∑ 2^(21 - |w|) = 2^21`), and no commutatively equivalent prefix set. -/
theorem theorem_1_witness :
    (∀ w, ncC.coeff w = 0 ∨ ncC.coeff w = 1) ∧
    ncPoly codeC = ncC ∧
    IsMaximalCode (codeC : Set Word) ∧
    (¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent (codeC : Set Word) B) ∧
    codeC.card = 307 ∧
    (∀ w ∈ codeC, w.length ≤ 21) ∧
    (∃ w ∈ codeC, w.length = 21) ∧
    (∑ w ∈ codeC, (2 : ℕ) ^ (21 - w.length) = 2 ^ 21) :=
  ⟨ncC_coeff_zero_or_one, ncPoly_codeC_eq_ncC, codeC_isMaximalCode,
   codeC_no_comm_equiv_prefix, codeC_card, codeC_len_le, codeC_exists_len_21,
   codeC_kraft_nat⟩

/-- **Section 5 (unique negative quotient coefficient)**: The commutative quotient
`p * q = (1 - \overline{C}) / (1 - a - b)` has coefficient `-1` at `a^5 b^4`, and
every other coefficient is nonnegative. -/
theorem section_5_quotient_negativity :
    oneSubAB * (polyP * polyQ) = 1 - commPoly codeC ∧
    (polyP * polyQ).coeff (abDeg 5 4) = -1 ∧
    ∀ m : Letter →₀ ℕ, m ≠ abDeg 5 4 → 0 ≤ (polyP * polyQ).coeff m :=
  ⟨oneSubAB_mul_polyP_polyQ, pq_coeff_5_4, pq_coeff_nonneg_of_ne⟩

/-- **Section 6 (code properties)**: `codeC` is neither prefix nor suffix, is
synchronized, and contains the pure-letter codewords `aaa` and `bbbb`. -/
theorem section_6_code_properties :
    ¬ IsPrefixSet (codeC : Set Word) ∧
    ¬ IsSuffixSet (codeC : Set Word) ∧
    IsSynchronized (codeC : Set Word) ∧
    ([Letter.a, Letter.a, Letter.a] : Word) ∈ codeC ∧
    ([Letter.b, Letter.b, Letter.b, Letter.b] : Word) ∈ codeC :=
  ⟨codeC_not_prefix, codeC_not_suffix, codeC_isSynchronized, mem_codeC_aaa, mem_codeC_bbbb⟩

/-- **Theorem 2 (Section 6, complete irreducible factorization)**: In `ℤ[a, b]`,
the quotient `(1 - \overline{C}) / (1 - a - b)` is the product of two
non-associated irreducible polynomials `polyP` and `polyQ`, each of total
degree `10`. -/
theorem theorem_2_irreducible_factors :
    oneSubAB * (polyP * polyQ) = 1 - commPoly codeC ∧
    Irreducible polyP ∧
    Irreducible polyQ ∧
    polyP.totalDegree = 10 ∧
    polyQ.totalDegree = 10 ∧
    ¬ Associated polyP polyQ :=
  ⟨oneSubAB_mul_polyP_polyQ, polyP_irreducible, polyQ_irreducible,
   polyP_totalDegree, polyQ_totalDegree, polyP_not_associated_polyQ⟩

/-- **Section 6 (letter probabilities)**: On `a + b = 1`, the mean codeword
length `(a ∂_a + b ∂_b)\overline{C}` equals `p * q`, and `q` agrees on `a + b = 1`
with the polynomial `polyQPos = (1 + ab(a + b - 1)) * q`, whose coefficients are
all nonnegative. -/
theorem section_6_letter_probabilities :
    (∀ (R : Type) [CommRing R] (a b : R), a + b = 1 →
      (∑ w ∈ codeC, (w.length : R) * a ^ (w.count Letter.a) * b ^ (w.count Letter.b) =
        a * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (commPoly codeC)) +
        b * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (commPoly codeC))) ∧
      (a * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (commPoly codeC)) +
        b * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (commPoly codeC)) =
        MvPolynomial.aeval (abEval a b) (polyP * polyQ))) ∧
    (∀ m : Letter →₀ ℕ, 0 ≤ polyQPos.coeff m) ∧
    (∀ (R : Type) [CommRing R] (a b : R), a + b = 1 →
      MvPolynomial.aeval (abEval a b) polyQPos = MvPolynomial.aeval (abEval a b) polyQ) :=
  section_6_letter_probabilities_proof

/-- **Section 7 (finite completion of the 39 words)**: The 39 eligible words
`codeC39 ⊆ codeC` admit the finite maximal completion `codeC`, require `127`
of the `126 = C(9, 4)` words of composition `(5, 4)`, and no superset of
`codeC39` is commutatively equivalent to a prefix set. -/
theorem section_7_finite_completion_39 :
    codeC39.card = 39 ∧
    (∑ w ∈ codeC39, Nat.choose (9 - w.length) (5 - w.count Letter.a)) = 127 ∧
    Nat.choose 9 4 = 126 ∧
    codeC39 ⊆ codeC ∧
    IsMaximalCode (codeC : Set Word) ∧
    ∀ S : Set Word, (codeC39 : Set Word) ⊆ S →
      ¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent S B :=
  ⟨codeC39_card, codeC39_places, by decide, Finset.filter_subset _ codeC,
   codeC_isMaximalCode, fun _ hsub => codeC39_no_comm_equiv_prefix hsub⟩

/-- **Section 7 (failure of positive factorization)**: `codeC` admits no
positive factorization `1 - C = P'(1 - A)Q'` in `ℤ⟨a, b⟩`. -/
theorem section_7_no_positive_factorization :
    ¬ HasPositiveFactorization codeC :=
  codeC_no_positive_factorization

/-- **Corollary 3 (exact amplified family)**: For every `r : ℕ`, `codeCr r` is
a finite maximal binary code whose commutative quotient `Qr` has exact negative
coefficients `-(12 ^ i)` at `(5 + 6i, 4 + 9i)` for `0 ≤ i ≤ r`, and no other
negative coefficients. -/
theorem corollary_3_exact_family (r : ℕ) :
    IsMaximalCode (codeCr r : Set Word) ∧
    ∃ Qr : MvPolynomial Letter ℤ,
      oneSubAB * Qr = 1 - commPoly (codeCr r) ∧
      (∀ i ≤ r, Qr.coeff (abDeg (5 + 6 * i) (4 + 9 * i)) = -((12 : ℤ) ^ i)) ∧
      (∀ m : Letter →₀ ℕ, Qr.coeff m < 0 ↔ ∃ i ≤ r, m = abDeg (5 + 6 * i) (4 + 9 * i)) :=
  corollary_3_exact_family_proof r

/-- **Corollary 3 (unbounded negative coefficients and magnitudes)**: For finite
maximal binary codes, both the number of negative coefficients of the
commutative quotient and their absolute values are unbounded. -/
theorem corollary_3_unbounded_negatives (N : ℕ) :
    ∃ (C : Finset Word) (Q : MvPolynomial Letter ℤ),
      IsMaximalCode (C : Set Word) ∧
      oneSubAB * Q = 1 - commPoly C ∧
      N < (Q.support.filter fun m => Q.coeff m < 0).card ∧
      ∃ m : Letter →₀ ℕ, Q.coeff m < -(N : ℤ) :=
  corollary_3_unbounded_negatives_proof N

end CommutativeEquivalenceCounterexamplePalomar
