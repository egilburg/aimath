module

public import FiniteMonoidMortality

@[expose] public section

set_option autoImplicit false

/-!
# Solution for `mortality`

Proves all 18 declarations stated in `Challenge.lean` and listed in
`comparator.json` directly from the ported `FiniteMonoidMortality` library,
with zero `sorry` and only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

open scoped BigOperators

namespace FiniteMonoidMortalityPalomar

open FiniteMonoidMortality

/-- **Theorem 2.1 (real minimum rank)**: Every finite real `n × n` matrix monoid has a word
attaining its minimum rank `s` of length at most `B(n, s)`. -/
theorem theorem_minimum_rank_real {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℝ)
    (hfinite : (Set.range (matrixWord M)).Finite) :
    ∃ w : List A,
      (∀ v : List A, (matrixWord M w).rank ≤ (matrixWord M v).rank) ∧
      w.length ≤ minimumRankBound n (matrixWord M w).rank :=
  exists_minimum_rank_word_real_of_finite M hfinite

/-- **Theorem 2.1 (rational minimum rank)**: Same minimum-rank bound over `ℚ`. -/
theorem theorem_minimum_rank_rational {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℚ)
    (hfinite : (Set.range (matrixWord M)).Finite) :
    ∃ w : List A,
      (∀ v : List A, (matrixWord M w).rank ≤ (matrixWord M v).rank) ∧
      w.length ≤ minimumRankBound n (matrixWord M w).rank :=
  exists_minimum_rank_word_rational_of_finite M hfinite

/-- **Theorem 2.1 (real mortality specialization)**: Every mortal finite real `n × n` matrix
monoid has a zero word of length at most `B(n, 0) = n * 2^n - n*(n + 1)/2`. -/
theorem theorem_mortality_real {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℝ)
    (hfinite : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ z : List A, matrixWord M z = 0) :
    ∃ z : List A, matrixWord M z = 0 ∧ z.length ≤ improvedMortalityBound n :=
  exists_improved_short_zero_word_of_finite_real_monoid M hfinite hzero

/-- **Theorem 2.1 (rational mortality specialization)**: Same mortality bound over `ℚ`. -/
theorem theorem_mortality_rational {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℚ)
    (hfinite : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ z : List A, matrixWord M z = 0) :
    ∃ z : List A, matrixWord M z = 0 ∧ z.length ≤ improvedMortalityBound n :=
  exists_improved_short_zero_word_of_finite_rational_monoid M hfinite hzero

/-- **Theorem 2.1 boundary values and eq. (1)**: `B(n, n) = 0`, `B(n, 0) = n * 2^n - n*(n+1)/2`,
and for `n ≥ 2` the exact improvement over r2's bound `b(n)` is `2^(n - 2) * (n - 1) * (n - 2)`. -/
theorem theorem_minimum_rank_boundaries_and_r2_comparison (n : ℕ) :
    minimumRankBound n n = 0 ∧
    minimumRankBound n 0 = n * 2 ^ n - n * (n + 1) / 2 ∧
    (2 ≤ n →
      2 ^ (n - 1) + (2 ^ (n - 1) - 1) * (n * (n + 1) / 2) =
        improvedMortalityBound n + 2 ^ (n - 2) * (n - 1) * (n - 2)) := by
  refine ⟨minimumRankBound_full n, minimumRankBound_zero n, fun hn => ?_⟩
  simpa only [mortalityBudget_full, improvedMortalityBound] using mortalityBudget_comparison n hn

/-- **Theorem 6.1 (real planar upper bound)**: Every mortal finite monoid of real `2 × 2`
matrices has a zero word of length at most `4`. -/
theorem theorem_plane_upper_real {Alphabet : Type*}
    (M : Alphabet → Matrix (Fin 2) (Fin 2) ℝ)
    (hf : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ w : List Alphabet, matrixWord M w = 0) :
    ∃ w : List Alphabet, matrixWord M w = 0 ∧ w.length ≤ 4 :=
  exists_zero_word_length_le_four_real M hf hzero

/-- **Theorem 6.1 (rational planar upper bound)**: Every mortal finite monoid of rational `2 × 2`
matrices has a zero word of length at most `4`. -/
theorem theorem_plane_upper_rational {Alphabet : Type*}
    (M : Alphabet → Matrix (Fin 2) (Fin 2) ℚ)
    (hf : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ w : List Alphabet, matrixWord M w = 0) :
    ∃ w : List Alphabet, matrixWord M w = 0 ∧ w.length ≤ 4 :=
  exists_zero_word_length_le_four_rational M hf hzero

/-- **Theorem 6.1 (planar sharpness)**: The explicit integer pair `(R, P)` generates a finite
monoid with shortest zero word of exact length `4`. -/
theorem theorem_plane_sharp_example :
    (Set.range (matrixWord mortalityExample)).Finite ∧
    (∃ w : List Bool, matrixWord mortalityExample w = 0 ∧ w.length = 4) ∧
    (∀ w : List Bool, matrixWord mortalityExample w = 0 → 4 ≤ w.length) :=
  mortalityExample_threshold_four

/-- **Theorem 7.1 (invariant flag bound)**: Along an invariant flag `0 = V_0, ..., V_n = E`, a
finite mortal monoid has a zero word of length at most `∑_{i < n} f(dim(V_{i+1} / V_i))`. -/
theorem theorem_invariant_flag {E A : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : A → Module.End ℝ E) (V : ℕ → Submodule ℝ E)
    (n : ℕ) (hbot : V 0 = ⊥) (htop : V n = ⊤)
    (hV : ∀ a i, i ≤ n → ∀ x ∈ V i, T a x ∈ V i)
    (hf : (Set.range (endWord T)).Finite) (hz : ∃ w, endWord T w = 0) :
    ∃ w : List A, endWord T w = 0 ∧
      w.length ≤ ((List.range n).map (fun i =>
        factorMortalityBound (Module.finrank ℝ (flagSection (V (i + 1)) (V i))))).sum :=
  exists_zero_word_of_invariant_flag T V n hbot htop hV hf hz

/-- **Theorem 7.1 (prescribed small factors)**: With `k1` one-dimensional and `k2`
two-dimensional flag factors, a zero word exists of length at most `k1 + 4 * k2`. -/
theorem theorem_invariant_flag_prescribed_small_factors {E A : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : A → Module.End ℝ E) (V : ℕ → Submodule ℝ E)
    (n k1 k2 : ℕ) (hbot : V 0 = ⊥) (htop : V n = ⊤)
    (hsmall : ∀ i < n, Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 1 ∨
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 2)
    (hk1 : ((List.range n).map (fun i =>
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)))).count 1 = k1)
    (hk2 : ((List.range n).map (fun i =>
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)))).count 2 = k2)
    (hV : ∀ a i, i ≤ n → ∀ x ∈ V i, T a x ∈ V i)
    (hf : (Set.range (endWord T)).Finite) (hz : ∃ w, endWord T w = 0) :
    ∃ w : List A, endWord T w = 0 ∧ w.length ≤ k1 + 4 * k2 :=
  exists_zero_word_prescribed_small_factors T V n k1 k2 hbot htop hsmall hk1 hk2 hV hf hz

/-- **Theorem 7.1 (linear bound for small factors)**: Along a nested invariant flag with
all factor dimensions in `{1, 2}`, a zero word exists of length at most `2 * dim E`. -/
theorem theorem_invariant_flag_linear_small_factors {E A : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : A → Module.End ℝ E) (V : ℕ → Submodule ℝ E)
    (n : ℕ) (hbot : V 0 = ⊥) (htop : V n = ⊤)
    (hmono : ∀ i < n, V i ≤ V (i + 1))
    (hsmall : ∀ i < n, Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 1 ∨
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 2)
    (hV : ∀ a i, i ≤ n → ∀ x ∈ V i, T a x ∈ V i)
    (hf : (Set.range (endWord T)).Finite) (hz : ∃ w, endWord T w = 0) :
    ∃ w : List A, endWord T w = 0 ∧ w.length ≤ 2 * Module.finrank ℝ E :=
  exists_zero_word_linear_bound_of_small_factors T V n hbot htop hmono hsmall hV hf hz

/-- **Proposition 7.2 (sharp small-factor integer block systems)**: For every `k1, k2 : ℕ`, the
explicit integer block system has dimension `k1 + 2 * k2`, finite product monoid, and exact
mortality threshold `k1 + 4 * k2`. -/
theorem proposition_sharp_small_blocks (k1 k2 : ℕ) :
    Fintype.card (Σ i : smallBlockIndex k1 k2, Fin (smallBlockDim i)) = k1 + 2 * k2 ∧
    (Set.range (matrixWord (blockMortalityDigit smallBlockDim
      (@smallBlockDigit k1 k2)))).Finite ∧
    (∃ w, matrixWord (blockMortalityDigit smallBlockDim (@smallBlockDigit k1 k2)) w = 0 ∧
      w.length = k1 + 4 * k2) ∧
    (∀ w, matrixWord (blockMortalityDigit smallBlockDim (@smallBlockDigit k1 k2)) w = 0 →
      k1 + 4 * k2 ≤ w.length) :=
  sharp_small_block_threshold k1 k2

/-- **Proposition 7.2 (real planar block irreducibility)**: The real action of `R` on `ℝ^2` has
no nontrivial invariant subspace. -/
theorem proposition_planar_block_irreducible (U : Submodule ℝ (Fin 2 → ℝ))
    (hU : ∀ x ∈ U, (mortalityRotation.map (Int.castRingHom ℝ)).mulVec x ∈ U) :
    U = ⊥ ∨ U = ⊤ :=
  mortalityRotation_irreducible U hU

/-- **Proposition 8.1 (boundary for the finiteness hypothesis)**: For every `N : ℕ`, two
real-linear operators on `ℂ ≃ ℝ^2` generate a bounded mortal monoid, each generator has finite
powers, and no word of length at most `N` is zero. -/
theorem proposition_bounded_periodic_no_uniform_bound (N : ℕ) :
    Module.finrank ℝ ℂ = 2 ∧
    ∃ T : Bool → (ℂ →L[ℝ] ℂ),
      Bornology.IsBounded (Set.range (continuousWord T)) ∧
      (∀ a, (Set.range (fun k : ℕ => (T a) ^ k)).Finite) ∧
      (∃ w, continuousWord T w = 0) ∧
      (∀ w, w.length ≤ N → continuousWord T w ≠ 0) :=
  bounded_periodic_mortality_no_uniform_bound N

/-- **Theorem 9.1 (real compressed witness)**: Every finite real `n × n` matrix monoid has a
valid nonempty straight-line program attaining minimum rank `s` with expanded length at most
`B(n, s)` and at most `mortalitySLPGateBound n` gates. -/
theorem theorem_slp_real {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℝ)
    (hf : (Set.range (matrixWord M)).Finite) :
    ∃ p : List (WordGate A), wordProgramValid p ∧ 0 < p.length ∧
      (∀ v, (matrixWord M (wordProgramRoot p)).rank ≤ (matrixWord M v).rank) ∧
      (wordProgramRoot p).length ≤ minimumRankBound n (matrixWord M (wordProgramRoot p)).rank ∧
      p.length ≤ mortalitySLPGateBound n :=
  exists_minimum_rank_slp_real_of_finite M hf

/-- **Theorem 9.1 (rational compressed witness)**: Same SLP existence bound over `ℚ`. -/
theorem theorem_slp_rational {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℚ)
    (hf : (Set.range (matrixWord M)).Finite) :
    ∃ p : List (WordGate A), wordProgramValid p ∧ 0 < p.length ∧
      (∀ v, (matrixWord M (wordProgramRoot p)).rank ≤ (matrixWord M v).rank) ∧
      (wordProgramRoot p).length ≤ minimumRankBound n (matrixWord M (wordProgramRoot p)).rank ∧
      p.length ≤ mortalitySLPGateBound n :=
  exists_minimum_rank_slp_rational_of_finite M hf

/-- **Theorem 9.1 (monoid evaluation correctness)**: Evaluating a straight-line program's gates
in any monoid `R` produces the same element as evaluating its expanded root word. -/
theorem theorem_slp_value_correct {A R : Type*} [Monoid R]
    (M : A → R) (p : List (WordGate A)) :
    wordProgramValue M p = ((wordProgramRoot p).map M).prod :=
  wordProgramValue_correct M p

/-- **Theorem 9.1 (exact cubic gate formula)**: `mortalitySLPGateBound n = n^3 + n^2 + 3*n + 1`
(and in particular `≤ n^3 + n^2 + 3*n + 1`). -/
theorem theorem_slp_gate_bound_cubic (n : ℕ) :
    mortalitySLPGateBound n = n ^ 3 + n ^ 2 + 3 * n + 1 := by
  have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    rw [← rankTriangle_eq]
    exact rankTriangle_twice n
  unfold mortalitySLPGateBound
  have h2 : 2 * (1 + n * (n + 1) / 2) = 2 + n * (n + 1) := by omega
  rw [h2]
  ring

end FiniteMonoidMortalityPalomar
