module

public import Solution

@[expose] public section

/-!
# Full Verification Audit for `GroupsOfCodesQuestion5` (Palomar Package)

Runs `#check` and `#print axioms` on key internal library declarations across all
nine sections of *Groups of codes: Local degree and the Frobenius question*
(Short draft 2, 26 December 2026) as well as all 8 Palomar Comparator endpoints
in `Solution.lean`.

Expected axioms for every declaration: strictly a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

open GroupsOfCodesQuestion5

set_option pp.funBinderTypes true

/-! ## 1. Internal Library Main Theorems and Key Structural Lemmas -/

#check @GroupsOfCodesQuestion5.flowerAutomaton_isTrimUnambiguousFor
#print axioms GroupsOfCodesQuestion5.flowerAutomaton_isTrimUnambiguousFor

#check @GroupsOfCodesQuestion5.local_group_faithful_action_thm
#print axioms GroupsOfCodesQuestion5.local_group_faithful_action_thm

#check @GroupsOfCodesQuestion5.comm_exists_common_root
#print axioms GroupsOfCodesQuestion5.comm_exists_common_root

#check @GroupsOfCodesQuestion5.exists_earliest_least_rotation
#print axioms GroupsOfCodesQuestion5.exists_earliest_least_rotation

#check @GroupsOfCodesQuestion5.telescoping_boundaries
#print axioms GroupsOfCodesQuestion5.telescoping_boundaries

#check @GroupsOfCodesQuestion5.theorem_A_local_degree_bound_thm
#print axioms GroupsOfCodesQuestion5.theorem_A_local_degree_bound_thm

#check @GroupsOfCodesQuestion5.sharpCode_flower_idempotent_explicit
#print axioms GroupsOfCodesQuestion5.sharpCode_flower_idempotent_explicit

#check @GroupsOfCodesQuestion5.theorem_A_explicit_sharpness_family_thm
#print axioms GroupsOfCodesQuestion5.theorem_A_explicit_sharpness_family_thm

#check @GroupsOfCodesQuestion5.theorem_A_empty_code_and_small_sharpness_thm
#print axioms GroupsOfCodesQuestion5.theorem_A_empty_code_and_small_sharpness_thm

#check @GroupsOfCodesQuestion5.section_6_kraft_mcmillan_maximality_thm
#print axioms GroupsOfCodesQuestion5.section_6_kraft_mcmillan_maximality_thm

#check @GroupsOfCodesQuestion5.isPermIso_minImages
#print axioms GroupsOfCodesQuestion5.isPermIso_minImages

#check @GroupsOfCodesQuestion5.isPermIso_minRankIdempotents
#print axioms GroupsOfCodesQuestion5.isPermIso_minRankIdempotents

#check @GroupsOfCodesQuestion5.section_5_flower_decoder_identification_thm
#print axioms GroupsOfCodesQuestion5.section_5_flower_decoder_identification_thm

#check @GroupsOfCodesQuestion5.DetAuto.letter_cycle_len_eq_d
#print axioms GroupsOfCodesQuestion5.DetAuto.letter_cycle_len_eq_d

#check @GroupsOfCodesQuestion5.DetAuto.MinFrobCtx.cycle_alignment
#print axioms GroupsOfCodesQuestion5.DetAuto.MinFrobCtx.cycle_alignment

#check @GroupsOfCodesQuestion5.DetAuto.MinFrobCtx.not_exists_minFrobCtx
#print axioms GroupsOfCodesQuestion5.DetAuto.MinFrobCtx.not_exists_minFrobCtx

#check @GroupsOfCodesQuestion5.dihedral5_isFrobeniusAction
#print axioms GroupsOfCodesQuestion5.dihedral5_isFrobeniusAction

#check @GroupsOfCodesQuestion5.theorem_B_no_frobenius_group_ge_four_thm
#print axioms GroupsOfCodesQuestion5.theorem_B_no_frobenius_group_ge_four_thm

#check @GroupsOfCodesQuestion5.section_9_degree_three_sharpness_thm
#print axioms GroupsOfCodesQuestion5.section_9_degree_three_sharpness_thm

/-! ## 2. Palomar Comparator Endpoints (`Solution.lean`) -/

#check @GroupsOfCodesQuestion5Palomar.local_group_faithful_action
#print axioms GroupsOfCodesQuestion5Palomar.local_group_faithful_action

#check @GroupsOfCodesQuestion5Palomar.theorem_A_local_degree_bound
#print axioms GroupsOfCodesQuestion5Palomar.theorem_A_local_degree_bound

#check @GroupsOfCodesQuestion5Palomar.theorem_A_empty_code_and_small_sharpness
#print axioms GroupsOfCodesQuestion5Palomar.theorem_A_empty_code_and_small_sharpness

#check @GroupsOfCodesQuestion5Palomar.theorem_A_explicit_sharpness_family
#print axioms GroupsOfCodesQuestion5Palomar.theorem_A_explicit_sharpness_family

#check @GroupsOfCodesQuestion5Palomar.section_5_flower_decoder_identification
#print axioms GroupsOfCodesQuestion5Palomar.section_5_flower_decoder_identification

#check @GroupsOfCodesQuestion5Palomar.section_6_kraft_mcmillan_maximality
#print axioms GroupsOfCodesQuestion5Palomar.section_6_kraft_mcmillan_maximality

#check @GroupsOfCodesQuestion5Palomar.theorem_B_no_frobenius_group_ge_four
#print axioms GroupsOfCodesQuestion5Palomar.theorem_B_no_frobenius_group_ge_four

#check @GroupsOfCodesQuestion5Palomar.section_9_degree_three_sharpness
#print axioms GroupsOfCodesQuestion5Palomar.section_9_degree_three_sharpness
