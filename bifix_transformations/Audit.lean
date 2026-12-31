module

public import Solution

@[expose] public section

/-!
# Full Verification Audit for `BifixTransformations` (Palomar Package)

Runs `#check` and `#print axioms` on key internal library declarations across all
sections of *Generating bifix codes in recurrent languages* (Draft 2, 31 December 2026)
as well as all 8 Palomar Comparator endpoints in `Solution.lean`.

Expected axioms for every declaration: strictly a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

open BifixTransformations

set_option pp.funBinderTypes true

/-! ## 1. Internal Library Main Theorems and Key Structural Lemmas -/

#check @BifixTransformations.parseCount_add_occCount
#print axioms BifixTransformations.parseCount_add_occCount

#check @BifixTransformations.hasCoverage_of_maximal
#print axioms BifixTransformations.hasCoverage_of_maximal

#check @BifixTransformations.hasCoverage_of_finite_degree
#print axioms BifixTransformations.hasCoverage_of_finite_degree

#check @BifixTransformations.exists_biInfFor
#print axioms BifixTransformations.exists_biInfFor

#check @BifixTransformations.cellCoverage_eq_degree
#print axioms BifixTransformations.cellCoverage_eq_degree

#check @BifixTransformations.enclCount_add_parseCount_eq_degree
#print axioms BifixTransformations.enclCount_add_parseCount_eq_degree

#check @BifixTransformations.exists_internal_of_ne_uniformLayer
#print axioms BifixTransformations.exists_internal_of_ne_uniformLayer

#check @BifixTransformations.exists_longestInternal
#print axioms BifixTransformations.exists_longestInternal

#check @BifixTransformations.parseCount_internal_lt_degree
#print axioms BifixTransformations.parseCount_internal_lt_degree

#check @BifixTransformations.no_inversion_of_longestInternal
#print axioms BifixTransformations.no_inversion_of_longestInternal

#check @BifixTransformations.isAssignedCopy_iff_parseCount_prefix
#print axioms BifixTransformations.isAssignedCopy_iff_parseCount_prefix

#check @BifixTransformations.isAssignedCopy_iff_parseCount_suffix
#print axioms BifixTransformations.isAssignedCopy_iff_parseCount_suffix

#check @BifixTransformations.isNewInterval_context_indep
#print axioms BifixTransformations.isNewInterval_context_indep

#check @BifixTransformations.isNewInterval_iff_mem_predecessorSet
#print axioms BifixTransformations.isNewInterval_iff_mem_predecessorSet

#check @BifixTransformations.predecessor_props
#print axioms BifixTransformations.predecessor_props

#check @BifixTransformations.modifiedMove_of_mem
#print axioms BifixTransformations.modifiedMove_of_mem

#check @BifixTransformations.isBifixCode_modifiedMove
#print axioms BifixTransformations.isBifixCode_modifiedMove

#check @BifixTransformations.flanklessCount_w_eq_one
#print axioms BifixTransformations.flanklessCount_w_eq_one

#check @BifixTransformations.parseCount_modifiedMove_add_flankless
#print axioms BifixTransformations.parseCount_modifiedMove_add_flankless

#check @BifixTransformations.single_move_theorem_proved
#print axioms BifixTransformations.single_move_theorem_proved

#check @BifixTransformations.containment_of_validMove
#print axioms BifixTransformations.containment_of_validMove

#check @BifixTransformations.leftQ0_star_mul_w_eq_w_mul_rightQ0_star
#print axioms BifixTransformations.leftQ0_star_mul_w_eq_w_mul_rightQ0_star

#check @BifixTransformations.uniformlyRecurrent_degree_preserved_iff
#print axioms BifixTransformations.uniformlyRecurrent_degree_preserved_iff

#check @BifixTransformations.parseCount_mono_infix
#print axioms BifixTransformations.parseCount_mono_infix

#check @BifixTransformations.flanklessCount_pos_of_mem_wD0StarIn
#print axioms BifixTransformations.flanklessCount_pos_of_mem_wD0StarIn

#check @BifixTransformations.uniformlyRecurrent_degree_iff
#print axioms BifixTransformations.uniformlyRecurrent_degree_iff

#check @BifixTransformations.empty_maximal_of_not_hasLetter
#print axioms BifixTransformations.empty_maximal_of_not_hasLetter

#check @BifixTransformations.potential_target_le_quadBound
#print axioms BifixTransformations.potential_target_le_quadBound

#check @BifixTransformations.any_validMoveChain_length_le
#print axioms BifixTransformations.any_validMoveChain_length_le

#check @BifixTransformations.generation_theorem_proved
#print axioms BifixTransformations.generation_theorem_proved

#check @BifixTransformations.parseCountC_eq_parseCount
#print axioms BifixTransformations.parseCountC_eq_parseCount

#check @BifixTransformations.predecessorC_eq_predecessorSet
#print axioms BifixTransformations.predecessorC_eq_predecessorSet

#check @BifixTransformations.degreeC_eq_degree
#print axioms BifixTransformations.degreeC_eq_degree

#check @BifixTransformations.targetMoveSeqC_sound
#print axioms BifixTransformations.targetMoveSeqC_sound

#check @BifixTransformations.nonempty_factors_card_le
#print axioms BifixTransformations.nonempty_factors_card_le

#check @BifixTransformations.targetMoveSeqWithCost_eq_and_poly
#print axioms BifixTransformations.targetMoveSeqWithCost_eq_and_poly

#check @BifixTransformations.fib_example_proved
#print axioms BifixTransformations.fib_example_proved

#check @BifixTransformations.periodic_overlapping_cuts_proved
#print axioms BifixTransformations.periodic_overlapping_cuts_proved

#check @BifixTransformations.counterexample_1_proved
#print axioms BifixTransformations.counterexample_1_proved

#check @BifixTransformations.counterexample_2_proved
#print axioms BifixTransformations.counterexample_2_proved

/-! ## 2. Palomar Comparator Endpoints (`Solution.lean`) -/

#check @BifixTransformationsPalomar.counting_and_enclosures
#print axioms BifixTransformationsPalomar.counting_and_enclosures

#check @BifixTransformationsPalomar.inverse_construction_and_tests
#print axioms BifixTransformationsPalomar.inverse_construction_and_tests

#check @BifixTransformationsPalomar.single_move_theorem
#print axioms BifixTransformationsPalomar.single_move_theorem

#check @BifixTransformationsPalomar.generation_theorem
#print axioms BifixTransformationsPalomar.generation_theorem

#check @BifixTransformationsPalomar.effective_algorithm_and_potential
#print axioms BifixTransformationsPalomar.effective_algorithm_and_potential

#check @BifixTransformationsPalomar.fibonacci_example
#print axioms BifixTransformationsPalomar.fibonacci_example

#check @BifixTransformationsPalomar.periodic_overlapping_cuts_example
#print axioms BifixTransformationsPalomar.periodic_overlapping_cuts_example

#check @BifixTransformationsPalomar.unrestricted_proposition_counterexamples
#print axioms BifixTransformationsPalomar.unrestricted_proposition_counterexamples
