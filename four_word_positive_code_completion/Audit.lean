module

public import Solution

@[expose] public section

/-!
# Verification audit — `FourWordCompletion` and `FourWordCompletionPalomar`

Prints the exact types (`pp.funBinderTypes true`) and transitive axioms of all
original r2 library endpoints and all 10 `FourWordCompletionPalomar` Comparator
endpoints in `Solution.lean`.

Expected axioms for every declaration: a subset of `[propext, Classical.choice, Quot.sound]`.
-/

open FourWordCompletion

set_option pp.funBinderTypes true

/-! ## Load-bearing definitions -/

#print Parses
#print Star
#print IsCode
#print IsMaximalCode
#print IsFiniteMaximalCompletion
#print concatMap
#print IsPositive
#print HasPositiveCompletion
#print CompletableNotPositive
#print fourWord
#print UniqueDecomp
#print SmallCodeCompletion
#print Series.mul
#print Series.one
#print Series.letters
#print Series.chr
#print liCode
#print LiPoly.coeff
#print LiPoly.pmul

/-! ## Theorem 1 -/

#check @main_theorem
#print axioms main_theorem

#check @exists_finite_maximal_completion
#print axioms exists_finite_maximal_completion

#check @not_bijective_concatMap
#print axioms not_bijective_concatMap

#check @fourWord_completableNotPositive
#print axioms fourWord_completableNotPositive

#check @least_size_four
#print axioms least_size_four

#check @fourWord_ncard
#print axioms fourWord_ncard

#check @fourWord_isCode
#print axioms fourWord_isCode

/-! ## Section 1: the factorization formulation -/

#check @Series.isPositive_iff_factorization
#print axioms Series.isPositive_iff_factorization

#check @Series.bijective_iff_factorization
#print axioms Series.bijective_iff_factorization

#check @Series.nil_mem_of_bijective
#print axioms Series.nil_mem_of_bijective

#check @Series.nil_mem_of_factorization
#print axioms Series.nil_mem_of_factorization

#check @Series.star_product_of_factorization
#print axioms Series.star_product_of_factorization

#check @Series.one_sub_chr_mul_chr_star
#print axioms Series.one_sub_chr_mul_chr_star

#check @Series.mul_assoc
#print axioms Series.mul_assoc

/-! ## Section 2: the obstruction -/

#check @bool_local_obstruction
#print axioms bool_local_obstruction

#check @local_obstruction
#print axioms local_obstruction

/-! ## Section 3: Li's construction and the completion -/

#check @LiPoly.one_sub_liCode_eq
#print axioms LiPoly.one_sub_liCode_eq

#check @LiPoly.one_sub_liCode_eq_factorization
#print axioms LiPoly.one_sub_liCode_eq_factorization

#check @LiPoly.coeff_B
#print axioms LiPoly.coeff_B

#check @LiPoly.coeff_pmul
#print axioms LiPoly.coeff_pmul

#check @LiPoly.coeff_Cpoly
#print axioms LiPoly.coeff_Cpoly

#check @LiPoly.coeff_C0
#print axioms LiPoly.coeff_C0

#check @LiPoly.c0Words_card
#print axioms LiPoly.c0Words_card

#check @LiPoly.coeff_T
#print axioms LiPoly.coeff_T

#check @LiPoly.liCode_kraft
#print axioms LiPoly.liCode_kraft

#check @liCode_isCode
#print axioms liCode_isCode

#check @liCode_isMaximalCode
#print axioms liCode_isMaximalCode

#check @liCode_ncard
#print axioms liCode_ncard

#check @liCode_length_le
#print axioms liCode_length_le

#check @exists_liCode_length_eq
#print axioms exists_liCode_length_eq

#check @fourWord_subset_liCode
#print axioms fourWord_subset_liCode

#check @liCode_isFiniteMaximalCompletion
#print axioms liCode_isFiniteMaximalCompletion

#check @completion_isCode
#print axioms completion_isCode

#check @completion_isMaximalCode
#print axioms completion_isMaximalCode

#check @completion_finite
#print axioms completion_finite

#check @fourWord_subset_completion
#print axioms fourWord_subset_completion

#check @completion_max_length
#print axioms completion_max_length

/-! ## Section 4: other sharp parameters -/

#check @unary_code_subsingleton
#print axioms unary_code_subsingleton

#check @power_isMaximalCode
#print axioms power_isMaximalCode

#check @power_isPositive
#print axioms power_isPositive

#check @unary_hasPositiveCompletion
#print axioms unary_hasPositiveCompletion

#check @two_letters_necessary
#print axioms two_letters_necessary

#check @LiPoly.Q0_signs
#print axioms LiPoly.Q0_signs

#check @LiPoly.coeff_Q0
#print axioms LiPoly.coeff_Q0

#check @LiPoly.coeff_S0
#print axioms LiPoly.coeff_S0

#check @LiPoly.S0_characteristic
#print axioms LiPoly.S0_characteristic

#check @Series.bijective_of_nonneg_factorization
#print axioms Series.bijective_of_nonneg_factorization

#check @LiPoly.no_nonneg_factorization
#print axioms LiPoly.no_nonneg_factorization

#check @consistent_through_five
#print axioms consistent_through_five

/-! ## Palomar Comparator endpoints (`FourWordCompletionPalomar`) -/

#check @FourWordCompletionPalomar.theorem_1_main
#print axioms FourWordCompletionPalomar.theorem_1_main

#check @FourWordCompletionPalomar.theorem_1_four_word_completable_not_positive
#print axioms FourWordCompletionPalomar.theorem_1_four_word_completable_not_positive

#check @FourWordCompletionPalomar.theorem_1_least_size_four
#print axioms FourWordCompletionPalomar.theorem_1_least_size_four

#check @FourWordCompletionPalomar.section_1_is_positive_iff_factorization
#print axioms FourWordCompletionPalomar.section_1_is_positive_iff_factorization

#check @FourWordCompletionPalomar.section_2_local_obstruction
#print axioms FourWordCompletionPalomar.section_2_local_obstruction

#check @FourWordCompletionPalomar.section_3_li_completion
#print axioms FourWordCompletionPalomar.section_3_li_completion

#check @FourWordCompletionPalomar.section_3_alphabet_enlargement
#print axioms FourWordCompletionPalomar.section_3_alphabet_enlargement

#check @FourWordCompletionPalomar.section_4_two_letters_necessary
#print axioms FourWordCompletionPalomar.section_4_two_letters_necessary

#check @FourWordCompletionPalomar.section_4_no_nonneg_factorization
#print axioms FourWordCompletionPalomar.section_4_no_nonneg_factorization

#check @FourWordCompletionPalomar.section_4_consistent_through_five
#print axioms FourWordCompletionPalomar.section_4_consistent_through_five
