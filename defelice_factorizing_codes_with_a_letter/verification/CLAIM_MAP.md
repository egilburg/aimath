# Claim map

Source report: *A Counterexample to De Felice's Problem on Factorizing Codes*, [public r5](https://github.com/egilburg/aimath/blob/b8997bed4405d345560e0d44026f3a4bdf360f6d/defelice_factorizing_codes_with_a_letter/defelice_factorizing_codes_with_a_letter.pdf).

All 9 Comparator endpoints live in [Challenge.lean](../Challenge.lean) (Mathlib-only statement file) and [Solution.lean](../Solution.lean) (namespace `DeFeliceLetterCodePalomar`), backed by the ported `DeFeliceLetterCode` library and its bundled prerequisite libraries (`ReutenauerFactorization`, `BoundedCodeFactors`, `BinaryNonfreeFactorization`). [Audit.lean](../Audit.lean) additionally checks all 55 original `r5` declarations across Sections 2–5 (64 transitive axiom checks total).

Note on section numbering: in the rendered PDF, Section 1 is *Document status and AI disclosure*, so the numbered mathematical results appear in Sections 2–5.

| Report claim | Comparator endpoint (`DeFeliceLetterCodePalomar`) | Backing declaration (`DeFeliceLetterCode`) | Notes |
|---|---|---|---|
| **Theorem 1** (Section 2, complete) | `theorem_1_main` | `thm_main` (`DeFeliceLetterCode.lean`) | Exact sharp minimum `1 + 12(q - 1)` for all finite alphabets `q ≥ 2` (attained for every prescribed letter, lower bound for all positively factorizing codes without assuming a letter codeword, both positive and integral shared-factor substitutions in both orientations) plus the unary singleton boundary (`q = 1`). |
| **Theorem 1** (Section 2, `q ≥ 2`) | `theorem_1_sharp_minimum` | `thm_sharp_minimum` (`DeFeliceLetterCode.lean`) | General sharp minimum `1 + 12(q - 1)` across all finite alphabets of size `q ≥ 2`. |
| **Theorem 1** (Section 2, binary `q = 2`) | `theorem_1_binary_sharp_minimum` | `thm_binary_sharp_minimum` (`DeFeliceLetterCode.lean`) | Binary specialization: exact minimum 13 codewords over every 2-letter alphabet. |
| **Theorem 1 / Section 5** (larger alphabets) | `theorem_1_prescribed_letter` | `thm_larger_alphabets` (`DeFeliceLetterCode.lean`, `LargerAlphabets.lean`) | Prescribed-letter minimizing witness of size `1 + 12(q - 1)` containing `[a₀]` outside both `Generated true` and `Generated false`. |
| **Theorem 1 / Section 5** (unary case) | `theorem_1_unary` | `unary_letter_code_eq_singleton` (`LargerAlphabets.lean`) | Over a unary alphabet (`q = 1`), any code containing the sole letter equals the singleton code and is finite, maximal, positively factorizing, and positively generated. |
| **Section 3** (13-word binary witness table) | `binary_witness_13` | `C₁₃_eq_words`, `C₁₃_isMaximalCode`, `C₁₃_posFactorizing`, `C₁₃_not_generatedSigned` (`Witness.lean`, `WitnessObstruction.lean`) | Exact match with the 13 printed codewords in Section 3, finite, maximal, positively factorizing, contains `[a]`, cardinality 13, neither prefix nor suffix, and outside both `Generated true` and `Generated false`. |
| **Lemma 2** (Section 3.1, `lem:unique`) | `lemma_2_unique_factors` | `lem_unique` (`DeFeliceLetterCode.lean`) aliases `C₁₃_unique_factorization` (`Witness.lean`) | Every normalized integral factorization `char C₁₃ - 1 = U (a + b - 1) V` with `U [] = V [] = 1` satisfies `U = P₁₃` and `V = S₁₃`. |
| **Section 4** (De Felice's two-term-factor theorem) | `two_term_factor_generatedPos` | `generatedPos_of_factor_card_two` (`TwoTermFactor.lean`) | Self-contained proof that any finite maximal positively factorizing code with left or right factor support of size 2 is positively generated from prefix and suffix codes. |
| **Section 4** (`3 × 3` factor reduction) | `three_by_three_generatedPos` | `three_by_three_generatedPos` (`LowerBound.lean`) | Every finite maximal positively factorizing code over a finite alphabet `q ≥ 2` whose two factors each have support size 3 is positively generated (via prefix- or suffix-closed composition). |

Additional library declarations audited in `Audit.lean`:
- Section 2 foundations (`Defs.lean`): constant-term normalization (`factorization_const_eq_one_of_nonneg`, `exists_normalized_of_integral_factorization`), composition and substitution invariants (`comp_isMaximalCode_operands`, `comp_factorizes`, `substRight_disjoint_and_factorizes`, `substLeft_disjoint_and_factorizes`), prefix/suffix factorizations (`prefix_iff_right_factor_one`, `suffix_iff_left_factor_one`), characteristic factors and cardinality (`PosFactorizing.char_factors`, `PosFactorizing.ncard_sub_one_eq`), and `Generated` closure properties (`pos_to_signed`, `finite`, `isMaximalCode`, `factorizes`, `reverse_iff`, `map_equiv`, `restrict_inj`).
- Section 3 obstruction steps (`WitnessObstruction.lean`): `P₁₃_irreducible`, `S₁₃_irreducible`, `C₁₃_not_comp_step`, `C₁₃_not_substRight_step`, `C₁₃_not_substLeft_step`, `C₁₃_not_generatedSigned_equiv`.
- Section 4 lower-bound helpers (`TwoTermFactor.lean`, `LowerBound.lean`): `generatedPos_of_right_factor_one_add_word`, `generatedPos_of_left_factor_one_add_word`, `generatedPos_of_prefixClosed_left`, `generatedPos_of_suffixClosed_right`, `general_lt_min_generatedPos`, `binary_three_by_three_generatedPos`, `binary_lt13_generatedPos`.
- Section 5 lift lemmas (`LargerAlphabets.lean` and `DeFeliceLetterCode.lean`): `liftedWitness_isPosFactorization`, `liftedWitness_isMaximalCode`, `liftedWitness_mem_letter`, `liftedWitness_ncard`, `restrict_liftedWitness_eq`, `liftedWitness_not_generatedSigned`.

Unformalized scope:
- The historical 205-word intermediate letter-containing example noted in Section 2 prose (obtained from De Felice's 256-word example before discovering the 13-word code).
- External literature comparisons in Section 2 (Berstel–Perrin–Reutenauer Example 14.1.3 / Exercise 14.1.7 and De Felice 2007 p. 715).
