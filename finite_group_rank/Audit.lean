module

public import Solution

@[expose] public section

/-!
# Full Verification Audit for `FiniteGroupRankConjecture` (Palomar Package)

Runs `#check` and `#print axioms` on key internal library declarations across all
sections of *Perrin's rank conjecture for bifix codes* (Draft 4, 31 December 2026)
as well as all 8 Palomar Comparator endpoints in `Solution.lean`.

Expected axioms for every declaration: strictly a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

open FiniteGroupRankConjecture

set_option pp.funBinderTypes true

/-! ## 1. Internal Library Main Theorems and Key Structural Lemmas -/

#check @FiniteGroupRankConjecture.syntaxMorph_eq_iff_syntacticEquiv
#print axioms FiniteGroupRankConjecture.syntaxMorph_eq_iff_syntacticEquiv

#check @FiniteGroupRankConjecture.maxSubgroupPermSet_iff_words
#print axioms FiniteGroupRankConjecture.maxSubgroupPermSet_iff_words

#check @FiniteGroupRankConjecture.branching_genCount_le
#print axioms FiniteGroupRankConjecture.branching_genCount_le

#check @FiniteGroupRankConjecture.prefixCode_rank_le_one_add_choose
#print axioms FiniteGroupRankConjecture.prefixCode_rank_le_one_add_choose

#check @FiniteGroupRankConjecture.uniform_lower_bound_of_prefixCode
#print axioms FiniteGroupRankConjecture.uniform_lower_bound_of_prefixCode

#check @FiniteGroupRankConjecture.uniform_lower_bound_of_rank
#print axioms FiniteGroupRankConjecture.uniform_lower_bound_of_rank

#check @FiniteGroupRankConjecture.empty_code_remark
#print axioms FiniteGroupRankConjecture.empty_code_remark

#check @FiniteGroupRankConjecture.minGenCount_le_freeRank_of_folded
#print axioms FiniteGroupRankConjecture.minGenCount_le_freeRank_of_folded

#check @FiniteGroupRankConjecture.different_ranks_example
#print axioms FiniteGroupRankConjecture.different_ranks_example

#check @FiniteGroupRankConjecture.binaryCode_card
#print axioms FiniteGroupRankConjecture.binaryCode_card

#check @FiniteGroupRankConjecture.binaryCode_isBifixCode
#print axioms FiniteGroupRankConjecture.binaryCode_isBifixCode

#check @FiniteGroupRankConjecture.binaryDecoder_isTrimMinimalFor
#print axioms FiniteGroupRankConjecture.binaryDecoder_isTrimMinimalFor

#check @FiniteGroupRankConjecture.binaryMoveWord_eval
#print axioms FiniteGroupRankConjecture.binaryMoveWord_eval

#check @FiniteGroupRankConjecture.rank2_sharpness
#print axioms FiniteGroupRankConjecture.rank2_sharpness

#check @FiniteGroupRankConjecture.cyclicCode_rank
#print axioms FiniteGroupRankConjecture.cyclicCode_rank

#check @FiniteGroupRankConjecture.even_idempotent_props
#print axioms FiniteGroupRankConjecture.even_idempotent_props

#check @FiniteGroupRankConjecture.even_omission_tree_gen
#print axioms FiniteGroupRankConjecture.even_omission_tree_gen

#check @FiniteGroupRankConjecture.ten_word_counterexample
#print axioms FiniteGroupRankConjecture.ten_word_counterexample

#check @FiniteGroupRankConjecture.targetToMonomialEquiv
#print axioms FiniteGroupRankConjecture.targetToMonomialEquiv

#check @FiniteGroupRankConjecture.monomialAffineGroup_genCount_ge
#print axioms FiniteGroupRankConjecture.monomialAffineGroup_genCount_ge

#check @FiniteGroupRankConjecture.monomialAffineGroup_minGenCount
#print axioms FiniteGroupRankConjecture.monomialAffineGroup_minGenCount

#check @FiniteGroupRankConjecture.choose_good_eta
#print axioms FiniteGroupRankConjecture.choose_good_eta

#check @FiniteGroupRankConjecture.choose_good_w
#print axioms FiniteGroupRankConjecture.choose_good_w

#check @FiniteGroupRankConjecture.projective_line_field_family_thm
#print axioms FiniteGroupRankConjecture.projective_line_field_family_thm

#check @FiniteGroupRankConjecture.infinite_family_all_ranks_thm
#print axioms FiniteGroupRankConjecture.infinite_family_all_ranks_thm

#check @FiniteGroupRankConjecture.best_coefficients_corollary_thm
#print axioms FiniteGroupRankConjecture.best_coefficients_corollary_thm

/-! ## 2. Palomar Comparator Endpoints (`Solution.lean`) -/

#check @FiniteGroupRankConjecturePalomar.uniform_lower_bound
#print axioms FiniteGroupRankConjecturePalomar.uniform_lower_bound

#check @FiniteGroupRankConjecturePalomar.binary_template_and_rank_two
#print axioms FiniteGroupRankConjecturePalomar.binary_template_and_rank_two

#check @FiniteGroupRankConjecturePalomar.ten_word_counterexample
#print axioms FiniteGroupRankConjecturePalomar.ten_word_counterexample

#check @FiniteGroupRankConjecturePalomar.even_omission_graph
#print axioms FiniteGroupRankConjecturePalomar.even_omission_graph

#check @FiniteGroupRankConjecturePalomar.projective_line_field_family
#print axioms FiniteGroupRankConjecturePalomar.projective_line_field_family

#check @FiniteGroupRankConjecturePalomar.monomial_group_generator_count
#print axioms FiniteGroupRankConjecturePalomar.monomial_group_generator_count

#check @FiniteGroupRankConjecturePalomar.infinite_family_all_ranks
#print axioms FiniteGroupRankConjecturePalomar.infinite_family_all_ranks

#check @FiniteGroupRankConjecturePalomar.best_coefficients_corollary
#print axioms FiniteGroupRankConjecturePalomar.best_coefficients_corollary
