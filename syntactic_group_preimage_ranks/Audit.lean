module

public import Solution

@[expose] public section

/-!
# Full Verification Audit for `SyntacticGroupPreimageRanks` (Palomar Package)

Runs `#check` and `#print axioms` on key internal library declarations across all
four sections of *Preimage ranks of syntactic groups: A counterexample and a sharp
bound for finite prefix codes* (Draft 1, 26 December 2026) as well as all 8 Palomar
Comparator endpoints in `Solution.lean`.

Expected axioms for every declaration: strictly a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

open SyntacticGroupPreimageRanks

set_option pp.funBinderTypes true

/-! ## 1. Internal Library Main Theorems and Key Structural Lemmas -/

#check @SyntacticGroupPreimageRanks.noBacktrack_mk_ne_one
#print axioms SyntacticGroupPreimageRanks.noBacktrack_mk_ne_one

#check @SyntacticGroupPreimageRanks.hasFreeRank_unique
#print axioms SyntacticGroupPreimageRanks.hasFreeRank_unique

#check @SyntacticGroupPreimageRanks.exists_spanningTree
#print axioms SyntacticGroupPreimageRanks.exists_spanningTree

#check @SyntacticGroupPreimageRanks.range_treeFundHom_eq_closedWalkSubgroup
#print axioms SyntacticGroupPreimageRanks.range_treeFundHom_eq_closedWalkSubgroup

#check @SyntacticGroupPreimageRanks.treeFundHom_injective_of_isFolded
#print axioms SyntacticGroupPreimageRanks.treeFundHom_injective_of_isFolded

#check @SyntacticGroupPreimageRanks.dirLoopSubgroup_eq_closedWalkSubgroup
#print axioms SyntacticGroupPreimageRanks.dirLoopSubgroup_eq_closedWalkSubgroup

#check @SyntacticGroupPreimageRanks.finite_spanningTree_card
#print axioms SyntacticGroupPreimageRanks.finite_spanningTree_card

#check @SyntacticGroupPreimageRanks.subgroup_is_free
#print axioms SyntacticGroupPreimageRanks.subgroup_is_free

#check @SyntacticGroupPreimageRanks.finite_stronglyConnected_rank
#print axioms SyntacticGroupPreimageRanks.finite_stronglyConnected_rank

#check @SyntacticGroupPreimageRanks.schreier_index_rank
#print axioms SyntacticGroupPreimageRanks.schreier_index_rank

#check @SyntacticGroupPreimageRanks.prefixDecoder_branch_sum
#print axioms SyntacticGroupPreimageRanks.prefixDecoder_branch_sum

#check @SyntacticGroupPreimageRanks.trimMinimal_of_prefixCode_props
#print axioms SyntacticGroupPreimageRanks.trimMinimal_of_prefixCode_props

#check @SyntacticGroupPreimageRanks.exists_trimMinimalFor
#print axioms SyntacticGroupPreimageRanks.exists_trimMinimalFor

#check @SyntacticGroupPreimageRanks.syntaxMorph_eq_iff
#print axioms SyntacticGroupPreimageRanks.syntaxMorph_eq_iff

#check @SyntacticGroupPreimageRanks.subsetSCCGraph_dirLoopSubgroup_eq
#print axioms SyntacticGroupPreimageRanks.subsetSCCGraph_dirLoopSubgroup_eq

#check @SyntacticGroupPreimageRanks.sum_powersetCard_prod_le_choose
#print axioms SyntacticGroupPreimageRanks.sum_powersetCard_prod_le_choose

#check @SyntacticGroupPreimageRanks.preimageSubgroup_relIndex_le'
#print axioms SyntacticGroupPreimageRanks.preimageSubgroup_relIndex_le'

#check @SyntacticGroupPreimageRanks.prefix_code_upper_bound
#print axioms SyntacticGroupPreimageRanks.prefix_code_upper_bound

#check @SyntacticGroupPreimageRanks.minimality_corollary
#print axioms SyntacticGroupPreimageRanks.minimality_corollary

#check @SyntacticGroupPreimageRanks.five_word_counterexample
#print axioms SyntacticGroupPreimageRanks.five_word_counterexample

#check @SyntacticGroupPreimageRanks.sharpDecoder_L_act
#print axioms SyntacticGroupPreimageRanks.sharpDecoder_L_act

#check @SyntacticGroupPreimageRanks.sharpBSubgroup_index
#print axioms SyntacticGroupPreimageRanks.sharpBSubgroup_index

#check @SyntacticGroupPreimageRanks.simultaneous_sharpness_family
#print axioms SyntacticGroupPreimageRanks.simultaneous_sharpness_family

#check @SyntacticGroupPreimageRanks.x4_instance
#print axioms SyntacticGroupPreimageRanks.x4_instance

#check @SyntacticGroupPreimageRanks.boundary_sharpness
#print axioms SyntacticGroupPreimageRanks.boundary_sharpness

/-! ## 2. Palomar Comparator Endpoints (`Solution.lean`) -/

#check @SyntacticGroupPreimageRanksPalomar.section_1_syntactic_monoid_and_faithful_action
#print axioms SyntacticGroupPreimageRanksPalomar.section_1_syntactic_monoid_and_faithful_action

#check @SyntacticGroupPreimageRanksPalomar.section_2_five_word_counterexample
#print axioms SyntacticGroupPreimageRanksPalomar.section_2_five_word_counterexample

#check @SyntacticGroupPreimageRanksPalomar.section_3_graph_rank_and_schreier
#print axioms SyntacticGroupPreimageRanksPalomar.section_3_graph_rank_and_schreier

#check @SyntacticGroupPreimageRanksPalomar.section_3_prefix_code_upper_bound
#print axioms SyntacticGroupPreimageRanksPalomar.section_3_prefix_code_upper_bound

#check @SyntacticGroupPreimageRanksPalomar.section_3_minimality_corollary
#print axioms SyntacticGroupPreimageRanksPalomar.section_3_minimality_corollary

#check @SyntacticGroupPreimageRanksPalomar.section_4_simultaneous_sharpness_family
#print axioms SyntacticGroupPreimageRanksPalomar.section_4_simultaneous_sharpness_family

#check @SyntacticGroupPreimageRanksPalomar.section_4_x4_instance
#print axioms SyntacticGroupPreimageRanksPalomar.section_4_x4_instance

#check @SyntacticGroupPreimageRanksPalomar.section_4_boundary_sharpness
#print axioms SyntacticGroupPreimageRanksPalomar.section_4_boundary_sharpness
