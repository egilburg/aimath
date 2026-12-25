module

public import Solution

@[expose] public section

/-!
# Verification Audit — `DeFeliceLetterCode` and `DeFeliceLetterCodePalomar`

Checks the exact exported types (with `pp.funBinderTypes true` so existential and
lambda witness types are printed explicitly) and transitive axioms of every public
theorem and major structural lemma in `DeFeliceLetterCode` (all 55 original `r5`
audit declarations) plus all 9 Comparator endpoints in `DeFeliceLetterCodePalomar`.

Expected axioms for every declaration: strictly a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

open DeFeliceLetterCode

set_option pp.funBinderTypes true

/-! ## 1. Main Theorem (`thm:main`) and Lemma 2 (`lem:unique`) -/

#check @thm_main
#print axioms thm_main

#check @thm_sharp_minimum
#print axioms thm_sharp_minimum

#check @thm_binary_sharp_minimum
#print axioms thm_binary_sharp_minimum

#check @thm_larger_alphabets
#print axioms thm_larger_alphabets

#check @unary_letter_code_eq_singleton
#print axioms unary_letter_code_eq_singleton

#check @lem_unique
#print axioms lem_unique

#check @C₁₃_unique_factorization
#print axioms C₁₃_unique_factorization

/-! ## 2. Section 2 Foundations (`Defs.lean`) -/

#check @factorization_const_eq_one_of_nonneg
#print axioms factorization_const_eq_one_of_nonneg

#check @exists_normalized_of_integral_factorization
#print axioms exists_normalized_of_integral_factorization

#check @comp_isMaximalCode_operands
#print axioms comp_isMaximalCode_operands

#check @comp_factorizes
#print axioms comp_factorizes

#check @substRight_disjoint_and_factorizes
#print axioms substRight_disjoint_and_factorizes

#check @substLeft_disjoint_and_factorizes
#print axioms substLeft_disjoint_and_factorizes

#check @prefix_iff_right_factor_one
#print axioms prefix_iff_right_factor_one

#check @suffix_iff_left_factor_one
#print axioms suffix_iff_left_factor_one

#check @PosFactorizing.char_factors
#print axioms PosFactorizing.char_factors

#check @PosFactorizing.ncard_sub_one_eq
#print axioms PosFactorizing.ncard_sub_one_eq

#check @Generated.pos_to_signed
#print axioms Generated.pos_to_signed

#check @Generated.finite
#print axioms Generated.finite

#check @Generated.isMaximalCode
#print axioms Generated.isMaximalCode

#check @Generated.factorizes
#print axioms Generated.factorizes

#check @Generated.reverse_iff
#print axioms Generated.reverse_iff

#check @Generated.map_equiv
#print axioms Generated.map_equiv

#check @Generated.restrict_inj
#print axioms Generated.restrict_inj

/-! ## 3. Section 3: Binary Witness & Obstruction (`Witness.lean`, `WitnessObstruction.lean`) -/

#check @C₁₃_eq_words
#print axioms C₁₃_eq_words

#check @C₁₃_finite
#print axioms C₁₃_finite

#check @C₁₃_ncard
#print axioms C₁₃_ncard

#check @C₁₃_isMaximalCode
#print axioms C₁₃_isMaximalCode

#check @C₁₃_posFactorizing
#print axioms C₁₃_posFactorizing

#check @C₁₃_mem_a
#print axioms C₁₃_mem_a

#check @C₁₃_not_prefix
#print axioms C₁₃_not_prefix

#check @C₁₃_not_suffix
#print axioms C₁₃_not_suffix

#check @P₁₃_irreducible
#print axioms P₁₃_irreducible

#check @S₁₃_irreducible
#print axioms S₁₃_irreducible

#check @C₁₃_not_comp_step
#print axioms C₁₃_not_comp_step

#check @C₁₃_not_substRight_step
#print axioms C₁₃_not_substRight_step

#check @C₁₃_not_substLeft_step
#print axioms C₁₃_not_substLeft_step

#check @C₁₃_not_generatedSigned_equiv
#print axioms C₁₃_not_generatedSigned_equiv

#check @C₁₃_not_generatedSigned
#print axioms C₁₃_not_generatedSigned

#check @C₁₃_not_generatedPos
#print axioms C₁₃_not_generatedPos

/-! ## 4. Section 4: De Felice Two-Term-Factor Theorem & Sharp Lower Bound -/

#check @generatedPos_of_right_factor_one_add_word
#print axioms generatedPos_of_right_factor_one_add_word

#check @generatedPos_of_left_factor_one_add_word
#print axioms generatedPos_of_left_factor_one_add_word

#check @generatedPos_of_factor_card_two
#print axioms generatedPos_of_factor_card_two

#check @generatedPos_of_prefixClosed_left
#print axioms generatedPos_of_prefixClosed_left

#check @generatedPos_of_suffixClosed_right
#print axioms generatedPos_of_suffixClosed_right

#check @three_by_three_generatedPos
#print axioms three_by_three_generatedPos

#check @general_lt_min_generatedPos
#print axioms general_lt_min_generatedPos

#check @binary_three_by_three_generatedPos
#print axioms binary_three_by_three_generatedPos

#check @binary_lt13_generatedPos
#print axioms binary_lt13_generatedPos

/-! ## 5. Section 5: Larger Alphabets -/

#check @liftedWitness_isPosFactorization
#print axioms liftedWitness_isPosFactorization

#check @liftedWitness_isMaximalCode
#print axioms liftedWitness_isMaximalCode

#check @liftedWitness_mem_letter
#print axioms liftedWitness_mem_letter

#check @liftedWitness_ncard
#print axioms liftedWitness_ncard

#check @restrict_liftedWitness_eq
#print axioms restrict_liftedWitness_eq

#check @liftedWitness_not_generatedSigned
#print axioms liftedWitness_not_generatedSigned

/-! ## 6. Comparator Endpoints (`DeFeliceLetterCodePalomar`) -/

#check @DeFeliceLetterCodePalomar.theorem_1_main
#print axioms DeFeliceLetterCodePalomar.theorem_1_main

#check @DeFeliceLetterCodePalomar.theorem_1_sharp_minimum
#print axioms DeFeliceLetterCodePalomar.theorem_1_sharp_minimum

#check @DeFeliceLetterCodePalomar.theorem_1_binary_sharp_minimum
#print axioms DeFeliceLetterCodePalomar.theorem_1_binary_sharp_minimum

#check @DeFeliceLetterCodePalomar.theorem_1_prescribed_letter
#print axioms DeFeliceLetterCodePalomar.theorem_1_prescribed_letter

#check @DeFeliceLetterCodePalomar.theorem_1_unary
#print axioms DeFeliceLetterCodePalomar.theorem_1_unary

#check @DeFeliceLetterCodePalomar.binary_witness_13
#print axioms DeFeliceLetterCodePalomar.binary_witness_13

#check @DeFeliceLetterCodePalomar.lemma_2_unique_factors
#print axioms DeFeliceLetterCodePalomar.lemma_2_unique_factors

#check @DeFeliceLetterCodePalomar.two_term_factor_generatedPos
#print axioms DeFeliceLetterCodePalomar.two_term_factor_generatedPos

#check @DeFeliceLetterCodePalomar.three_by_three_generatedPos
#print axioms DeFeliceLetterCodePalomar.three_by_three_generatedPos
