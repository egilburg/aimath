module

public import Solution

@[expose] public section

set_option pp.fullNames true

/-!
# Verification Audit for `BinaryTransfer`

Checks types (`#check`) and transitive axiom dependencies (`#print axioms`) for all
original r5 library declarations across `Stability`, `Transfer`, `FiveFactorOverlap`,
`Instance`, and `Foundation`, as well as all 9 `BinaryTransferPalomar` Comparator
endpoints in `Solution.lean`.
-/

-- === 1. Stability & Overlap Delay (`BinaryTransfer.Stability`) ===
#check BinaryTransfer.IsStable
#check BinaryTransfer.isFreeSubmonoid_iff_stable
#check BinaryTransfer.isStable_pullback
#check BinaryTransfer.OverlapCond
#check BinaryTransfer.overlapCond_implies_stable
#check BinaryTransfer.overlapCond_implies_isFreeSubmonoid
#check BinaryTransfer.overlapCond_pullback
#check BinaryTransfer.extendHom_append
#check BinaryTransfer.isRegular_preimage_hom

#print axioms BinaryTransfer.isFreeSubmonoid_iff_stable
#print axioms BinaryTransfer.isStable_pullback
#print axioms BinaryTransfer.overlapCond_implies_stable
#print axioms BinaryTransfer.overlapCond_implies_isFreeSubmonoid
#print axioms BinaryTransfer.overlapCond_pullback
#print axioms BinaryTransfer.extendHom_append
#print axioms BinaryTransfer.isRegular_preimage_hom

-- === 2. Binary Transfer — Theorem 1 (`BinaryTransfer.Transfer`) ===
#check BinaryTransfer.piGen_eGen
#check BinaryTransfer.eGen_append
#check BinaryTransfer.eGen_injective
#check BinaryTransfer.prepend_a_preserves_piGen_of_head_x
#check BinaryTransfer.transferK_isWordSubmonoid
#check BinaryTransfer.transferH_isWordSubmonoid
#check BinaryTransfer.preimage_eGen_transferK
#check BinaryTransfer.preimage_eGen_transferH
#check BinaryTransfer.preimage_eGen_transferFactors
#check BinaryTransfer.exists_unique_DStar_transferK
#check BinaryTransfer.orderedFactorization_transfer
#check BinaryTransfer.isFreeSubmonoid_transferK_iff
#check BinaryTransfer.isFreeSubmonoid_transferH_iff
#check BinaryTransfer.indecomposable_eGen_transferK
#check BinaryTransfer.not_isFinitelyGenerated_transferK
#check BinaryTransfer.dfaTransferK_accepts
#check BinaryTransfer.isRegular_transferK_iff
#check BinaryTransfer.isRegular_transferH_iff
#check BinaryTransfer.theorem_1_binary_transfer_succ
#check BinaryTransfer.theorem_1_binary_transfer

#print axioms BinaryTransfer.piGen_eGen
#print axioms BinaryTransfer.eGen_append
#print axioms BinaryTransfer.eGen_injective
#print axioms BinaryTransfer.prepend_a_preserves_piGen_of_head_x
#print axioms BinaryTransfer.transferK_isWordSubmonoid
#print axioms BinaryTransfer.transferH_isWordSubmonoid
#print axioms BinaryTransfer.preimage_eGen_transferK
#print axioms BinaryTransfer.preimage_eGen_transferH
#print axioms BinaryTransfer.preimage_eGen_transferFactors
#print axioms BinaryTransfer.exists_unique_DStar_transferK
#print axioms BinaryTransfer.orderedFactorization_transfer
#print axioms BinaryTransfer.isFreeSubmonoid_transferK_iff
#print axioms BinaryTransfer.isFreeSubmonoid_transferH_iff
#print axioms BinaryTransfer.indecomposable_eGen_transferK
#print axioms BinaryTransfer.not_isFinitelyGenerated_transferK
#print axioms BinaryTransfer.dfaTransferK_accepts
#print axioms BinaryTransfer.isRegular_transferK_iff
#print axioms BinaryTransfer.isRegular_transferH_iff
#print axioms BinaryTransfer.theorem_1_binary_transfer_succ
#print axioms BinaryTransfer.theorem_1_binary_transfer

-- === 3. Five-Factor Overlap Bound — Theorem 2 (`BinaryTransfer.FiveFactorOverlap`) ===
#check BinaryTransfer.leftFour_suffix_closed
#check BinaryTransfer.rightFour_prefix_closed
#check BinaryTransfer.leftFour_inter_rightFour
#check BinaryTransfer.depth2_mem_midThree
#check BinaryTransfer.depth2_ends_nonempty
#check BinaryTransfer.depth2_prefix_lt
#check BinaryTransfer.depth2_suffix_lt
#check BinaryTransfer.depth2_mem_of_prefix_suffix_length
#check BinaryTransfer.chain8_compress_left
#check BinaryTransfer.chain8_compress_right
#check BinaryTransfer.isFreeSubmonoid_implies_overlapCond_4_4
#check BinaryTransfer.theorem_2_five_factor_overlap_equiv

#print axioms BinaryTransfer.leftFour_suffix_closed
#print axioms BinaryTransfer.rightFour_prefix_closed
#print axioms BinaryTransfer.leftFour_inter_rightFour
#print axioms BinaryTransfer.depth2_mem_midThree
#print axioms BinaryTransfer.depth2_ends_nonempty
#print axioms BinaryTransfer.depth2_prefix_lt
#print axioms BinaryTransfer.depth2_suffix_lt
#print axioms BinaryTransfer.depth2_mem_of_prefix_suffix_length
#print axioms BinaryTransfer.chain8_compress_left
#print axioms BinaryTransfer.chain8_compress_right
#print axioms BinaryTransfer.isFreeSubmonoid_implies_overlapCond_4_4
#print axioms BinaryTransfer.theorem_2_five_factor_overlap_equiv

-- === 4. Binary Instance & Overlap Pullback (`BinaryTransfer.Instance`) ===
#check BinaryTransfer.factor4_last_starts_with_x
#check BinaryTransfer.binary_instance_from_transfer
#check BinaryTransfer.binary_middle_fails_all_overlapCond
#check BinaryTransfer.binary_middle_direct_counterexample
#check BinaryTransfer.binary_instance_summary
#check BinaryTransfer.transfer_overlapCond_pullback

#print axioms BinaryTransfer.factor4_last_starts_with_x
#print axioms BinaryTransfer.binary_instance_from_transfer
#print axioms BinaryTransfer.binary_middle_fails_all_overlapCond
#print axioms BinaryTransfer.binary_middle_direct_counterexample
#print axioms BinaryTransfer.binary_instance_summary
#print axioms BinaryTransfer.transfer_overlapCond_pullback

-- === 5. Explicit Four-Letter and Binary Examples & Unary Lower Bound ===
#check BinaryTransfer.Foundation.Sigma4.orderedFactorization_fourLetter
#print axioms BinaryTransfer.Foundation.Sigma4.orderedFactorization_fourLetter
#check BinaryTransfer.Foundation.Sigma4.L4_not_isFinitelyGenerated
#print axioms BinaryTransfer.Foundation.Sigma4.L4_not_isFinitelyGenerated
#check BinaryTransfer.Foundation.AB.orderedFactorization_binary
#print axioms BinaryTransfer.Foundation.AB.orderedFactorization_binary
#check BinaryTransfer.Foundation.AB.K1_isRegular
#print axioms BinaryTransfer.Foundation.AB.K1_isRegular
#check BinaryTransfer.Foundation.AB.K2_isRegular
#print axioms BinaryTransfer.Foundation.AB.K2_isRegular
#check BinaryTransfer.Foundation.AB.K3_isRegular
#print axioms BinaryTransfer.Foundation.AB.K3_isRegular
#check BinaryTransfer.Foundation.AB.K4_isRegular
#print axioms BinaryTransfer.Foundation.AB.K4_isRegular
#check BinaryTransfer.Foundation.AB.K5_isRegular
#print axioms BinaryTransfer.Foundation.AB.K5_isRegular
#check BinaryTransfer.Foundation.AB.K1_isFree
#print axioms BinaryTransfer.Foundation.AB.K1_isFree
#check BinaryTransfer.Foundation.AB.K2_isFree
#print axioms BinaryTransfer.Foundation.AB.K2_isFree
#check BinaryTransfer.Foundation.AB.K3_not_isFreeSubmonoid
#print axioms BinaryTransfer.Foundation.AB.K3_not_isFreeSubmonoid
#check BinaryTransfer.Foundation.AB.K4_isFree
#print axioms BinaryTransfer.Foundation.AB.K4_isFree
#check BinaryTransfer.Foundation.AB.K5_isFree
#print axioms BinaryTransfer.Foundation.AB.K5_isFree
#check BinaryTransfer.Foundation.AB.K3_infinite_indecomposables
#print axioms BinaryTransfer.Foundation.AB.K3_infinite_indecomposables
#check BinaryTransfer.Foundation.orderedFactorization_all_free_of_subsingleton
#print axioms BinaryTransfer.Foundation.orderedFactorization_all_free_of_subsingleton
#check BinaryTransfer.Foundation.orderedFactorization_nontrivial_eq_univ_of_subsingleton
#print axioms BinaryTransfer.Foundation.orderedFactorization_nontrivial_eq_univ_of_subsingleton

-- === 6. Palomar Comparator Endpoints (`Solution.lean`) ===
#check @BinaryTransferPalomar.section_1_stability_criterion
#check @BinaryTransferPalomar.theorem_1_binary_transfer
#check @BinaryTransferPalomar.section_3_four_letter_factorization
#check @BinaryTransferPalomar.section_3_explicit_binary_instance
#check @BinaryTransferPalomar.section_3_binary_instance_from_transfer
#check @BinaryTransferPalomar.section_3_unary_alphabet_minimality
#check @BinaryTransferPalomar.theorem_2_five_factor_overlap_equiv
#check @BinaryTransferPalomar.section_4_overlap_pullback
#check @BinaryTransferPalomar.section_4_binary_middle_direct_counterexample

#print axioms BinaryTransferPalomar.section_1_stability_criterion
#print axioms BinaryTransferPalomar.theorem_1_binary_transfer
#print axioms BinaryTransferPalomar.section_3_four_letter_factorization
#print axioms BinaryTransferPalomar.section_3_explicit_binary_instance
#print axioms BinaryTransferPalomar.section_3_binary_instance_from_transfer
#print axioms BinaryTransferPalomar.section_3_unary_alphabet_minimality
#print axioms BinaryTransferPalomar.theorem_2_five_factor_overlap_equiv
#print axioms BinaryTransferPalomar.section_4_overlap_pullback
#print axioms BinaryTransferPalomar.section_4_binary_middle_direct_counterexample
