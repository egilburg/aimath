# Claim map: *Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids*

This Lean `v4.37.1` project formalizes the claims of public revision `r4`
([report PDF](https://github.com/egilburg/aimath/blob/eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81/mortality/exponential_mortality_bound_for_finite_real_matrix_monoids.pdf),
10 September 2026) and exports 18 declarations through `Challenge.lean`,
`Solution.lean`, and `comparator.json`.

> **Section-numbering note.** In the rendered `r4` PDF, `disclosure.tex`
> occupies Section 1 (*Document status and AI disclosure*), so the mathematical
> sections are numbered Sections 2–10. The headline numbered results appear as
> Theorem 2.1 (and eq. (1)), Lemma 3.1, Lemmas 4.1–4.2, eq. (2), Theorem 6.1,
> Theorem 7.1, Proposition 7.2, Proposition 8.1, and Theorem 9.1 (numbered
> Theorems 1.1, 5.1, 6.1, 8.1 and Propositions 6.2, 7.1 in `r3`, before the
> numbered opening disclosure section was added in `r4`).

| Rendered PDF section (topic) | Lean declaration (`FiniteMonoidMortalityPalomar.*` in `Solution.lean`) | Underlying library declaration (`FiniteMonoidMortality.*`) | Status |
| --- | --- | --- | --- |
| §2, Theorem 2.1 (real minimum-rank bound `B(n, s)`) | `theorem_minimum_rank_real` | `exists_minimum_rank_word_real_of_finite` | Proved |
| §2, Theorem 2.1 (rational minimum-rank bound `B(n, s)`) | `theorem_minimum_rank_rational` | `exists_minimum_rank_word_rational_of_finite` | Proved |
| §2, Theorem 2.1 (real mortality specialization `B(n, 0)`) | `theorem_mortality_real` | `exists_improved_short_zero_word_of_finite_real_monoid` | Proved |
| §2, Theorem 2.1 (rational mortality specialization `B(n, 0)`) | `theorem_mortality_rational` | `exists_improved_short_zero_word_of_finite_rational_monoid` | Proved |
| §2, Theorem 2.1 boundaries & §2.1, eq. (1) (`b(n) - B(n, 0)`) | `theorem_minimum_rank_boundaries_and_r2_comparison` | `minimumRankBound_full`, `minimumRankBound_zero`, `mortalityBudget_full`, `mortalityBudget_comparison` | Proved |
| §6, Theorem 6.1 (real planar mortality upper bound `4`) | `theorem_plane_upper_real` | `exists_zero_word_length_le_four_real` | Proved |
| §6, Theorem 6.1 (rational planar mortality upper bound `4`) | `theorem_plane_upper_rational` | `exists_zero_word_length_le_four_rational` | Proved |
| §6, Theorem 6.1 (explicit integer planar threshold-4 witness) | `theorem_plane_sharp_example` | `mortalityExample_threshold_four` | Proved |
| §7, Theorem 7.1 (general invariant-flag additive bound) | `theorem_invariant_flag` | `exists_zero_word_of_invariant_flag` | Proved |
| §7, Theorem 7.1 (prescribed `k_1` 1D and `k_2` 2D factors: `k_1 + 4 k_2`) | `theorem_invariant_flag_prescribed_small_factors` | `exists_zero_word_prescribed_small_factors` | Proved |
| §7, Theorem 7.1 (linear `2 dim(E)` bound for 1D/2D factors) | `theorem_invariant_flag_linear_small_factors` | `exists_zero_word_linear_bound_of_small_factors` | Proved |
| §7, Proposition 7.2 (sharp integer block systems in dim `k_1 + 2 k_2`) | `proposition_sharp_small_blocks` | `sharp_small_block_threshold` | Proved |
| §7, Proposition 7.2 (real irreducibility of the planar rotation block) | `proposition_planar_block_irreducible` | `mortalityRotation_irreducible` | Proved |
| §8, Proposition 8.1 (bounded individually periodic planar counterexample) | `proposition_bounded_periodic_no_uniform_bound` | `bounded_periodic_mortality_no_uniform_bound` | Proved |
| §9, Theorem 9.1 (real minimum-rank SLP existence & gate bound) | `theorem_slp_real` | `exists_minimum_rank_slp_real_of_finite` | Proved |
| §9, Theorem 9.1 (rational minimum-rank SLP existence & gate bound) | `theorem_slp_rational` | `exists_minimum_rank_slp_rational_of_finite` | Proved |
| §9, Theorem 9.1 (monoid evaluation correctness of SLP) | `theorem_slp_value_correct` | `wordProgramValue_correct` | Proved |
| §9, Theorem 9.1 (exact cubic gate formula `n^3 + n^2 + 3n + 1`) | `theorem_slp_gate_bound_cubic` | `mortalitySLPGateBound`, `rankTriangle_eq`, `rankTriangle_twice` | Proved |

## Intermediate structural lemmas verified in `Audit.lean`

| Rendered PDF section (topic) | Underlying library declaration (`FiniteMonoidMortality.*`) | Status |
| --- | --- | --- |
| §3, Lemma 3.1 (escape from a subspace in at most `dim W` steps) | `exists_short_linearWord_not_mem` | Proved |
| §4, Lemma 4.1 (positive-definite invariant form on finite compressed returns) | `exists_invariant_posDef_of_finite_mul_mem` | Proved |
| §4, Lemma 4.2 (rank-sensitive sandwich drop in at most `c_r` steps) | `exists_rank_sensitive_sandwich_below_word` | Proved |
| §5, eq. (2) (exact additive descent budget identity) | `mortalityBudget_identity`, `mortalityBudget_at_minimum` | Proved |

## Key definitions and correspondence notes

- **Word products and conventions:** `matrixWord M w`, `endWord T w`, and `continuousWord T w` multiply letters in list order (`[] ↦ 1`), so on column vectors the rightmost letter acts first. The indexing alphabet `A` may be infinite; finiteness is required of the entire product monoid `Set.range (matrixWord M)` (or `Set.range (endWord T)`).
- **Natural-number subtraction in `B(n, s)`:** `minimumRankBound n s = n * 2^(n - s) + s * (s - 1) / 2 - n * (n + 1) / 2` adds the nonnegative terms before natural-number subtraction, matching the report's note after Theorem 2.1; `mortalityBudget_identity` and `mortalityBudget_at_minimum` certify agreement with the integer expression for `0 ≤ s ≤ n`.
- **Planar and block sharpness witnesses:** `theorem_plane_sharp_example` and `proposition_sharp_small_blocks` are formalized directly over `ℤ` (`mortalityRotation = !![-1, -1; 1, 0]`, `mortalityProjection = !![1, 0; 0, 0]`). Their interpretation over `ℝ` and `ℚ` via scalar extension and one-dimensional irreducibility are elementary prose consequences.
- **Invariant flag quotients:** `flagSection U V = U ⧸ V.comap U.subtype` represents `U / (U ∩ V)`. The general bound `theorem_invariant_flag` applies to arbitrary invariant subquotients; `theorem_invariant_flag_linear_small_factors` adds the monotonicity hypothesis `V i ≤ V (i + 1)` to equate the sum of factor dimensions with `Module.finrank ℝ E`. No general composition-series construction or Jordan–Hölder theorem is claimed.
- **Straight-line programs:** `WordGate A` uses reverse storage order (head gate is the output; dependencies lie in the tail via validated relative indices `wordProgramValid`). Empty gates count toward `p.length`. Theorem 9.1 asserts existence and monoid evaluation correctness only, with no polynomial-time synthesis or bit-complexity claim.
- **Outside declared formal scope:** Historical comparisons, the representation-image interpretation in Section 2, and bibliographic priority notes are prose statements rather than separate Lean declarations.

[Original r4 claim map](https://github.com/egilburg/aimath/blob/eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81/mortality/verification/CLAIM_MAP.txt)
