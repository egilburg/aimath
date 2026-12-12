import DecidingAbstractFreeness

set_option pp.funBinderTypes true
set_option pp.universes true

/-!
# Verification Audit — `DecidingAbstractFreeness`

Prints exact compiler-rendered theorem signatures (`#check`) and transitive axiom footprints
(`#print axioms`) for every advertised result of *Deciding abstract freeness in free associative
algebras*.
-/

open DecidingAbstractFreeness

-- §1 Main Theorem & Exact Equivalences
#check @DecidingAbstractFreeness.focused_main_theorem
#print axioms DecidingAbstractFreeness.focused_main_theorem

#check @DecidingAbstractFreeness.isFreeRingSubalgebra_iff_isFreeAlgSubalgebra
#print axioms DecidingAbstractFreeness.isFreeRingSubalgebra_iff_isFreeAlgSubalgebra

#check @DecidingAbstractFreeness.isFreeAlgSubalgebra_iff_exists_fin_basis
#print axioms DecidingAbstractFreeness.isFreeAlgSubalgebra_iff_exists_fin_basis

#check @DecidingAbstractFreeness.example_x_xSq_free
#print axioms DecidingAbstractFreeness.example_x_xSq_free

#check @DecidingAbstractFreeness.instEffectiveFieldRat
#print axioms DecidingAbstractFreeness.instEffectiveFieldRat

#check @DecidingAbstractFreeness.instEffectiveFieldFintype
#print axioms DecidingAbstractFreeness.instEffectiveFieldFintype

-- §2 Cycles and Abstract Freeness (Lemma)
#check @DecidingAbstractFreeness.quadratic_rewrite_criterion
#print axioms DecidingAbstractFreeness.quadratic_rewrite_criterion

#check @DecidingAbstractFreeness.quadratic_rewrite_displayed_freeBasis
#print axioms DecidingAbstractFreeness.quadratic_rewrite_displayed_freeBasis

#check @DecidingAbstractFreeness.oneCell_acyclic_necessary
#print axioms DecidingAbstractFreeness.oneCell_acyclic_necessary

-- §3 & Appendix: Post Correspondence, 12-Marker Compilation, and |A| ≥ 2 Embedding
#check @DecidingAbstractFreeness.not_computablePred_hasBinaryPCPSolution
#print axioms DecidingAbstractFreeness.not_computablePred_hasBinaryPCPSolution

#check @DecidingAbstractFreeness.pcp12WRS_outdegLeOne
#print axioms DecidingAbstractFreeness.pcp12WRS_outdegLeOne

#check @DecidingAbstractFreeness.pcp12WRS_oneCellAcyclic
#print axioms DecidingAbstractFreeness.pcp12WRS_oneCellAcyclic

#check @DecidingAbstractFreeness.pcp12WRS_cycle_ge_three_cells
#print axioms DecidingAbstractFreeness.pcp12WRS_cycle_ge_three_cells

#check @DecidingAbstractFreeness.pcp12WRS_hasCycle_iff
#print axioms DecidingAbstractFreeness.pcp12WRS_hasCycle_iff

#check @DecidingAbstractFreeness.pcp12WRS_isFreeAlg_iff
#print axioms DecidingAbstractFreeness.pcp12WRS_isFreeAlg_iff

#check @DecidingAbstractFreeness.computable_pcp12ToSignedTwoLetter
#print axioms DecidingAbstractFreeness.computable_pcp12ToSignedTwoLetter

#check @DecidingAbstractFreeness.pcp12ToSignedTwoLetter_free_iff
#print axioms DecidingAbstractFreeness.pcp12ToSignedTwoLetter_free_iff

#check @DecidingAbstractFreeness.pcp12ToSignedTwoLetter_deg_homog
#print axioms DecidingAbstractFreeness.pcp12ToSignedTwoLetter_deg_homog

#check @DecidingAbstractFreeness.pcp12_homog_reduction_of_two_le_card
#print axioms DecidingAbstractFreeness.pcp12_homog_reduction_of_two_le_card

#check @DecidingAbstractFreeness.undecidable_free_homog_of_two_le_card
#print axioms DecidingAbstractFreeness.undecidable_free_homog_of_two_le_card

#check @DecidingAbstractFreeness.undecidable_free_ring_homog_of_two_le_card
#print axioms DecidingAbstractFreeness.undecidable_free_ring_homog_of_two_le_card

#check @DecidingAbstractFreeness.undecidable_free_of_two_le_card
#print axioms DecidingAbstractFreeness.undecidable_free_of_two_le_card

#check @DecidingAbstractFreeness.undecidable_free_ring_of_two_le_card
#print axioms DecidingAbstractFreeness.undecidable_free_ring_of_two_le_card

-- §4 Decision on One Ambient Letter (Unary Algorithm)
#check @DecidingAbstractFreeness.decidable_free_one_letter
#print axioms DecidingAbstractFreeness.decidable_free_one_letter

#check @DecidingAbstractFreeness.decidable_free_of_card_eq_one
#print axioms DecidingAbstractFreeness.decidable_free_of_card_eq_one

#check @DecidingAbstractFreeness.decidable_free_ring_of_card_eq_one
#print axioms DecidingAbstractFreeness.decidable_free_ring_of_card_eq_one

-- §3 & Appendix: Binary embedding and arbitrary-alphabet transport
#check @DecidingAbstractFreeness.binaryHomogEmbed_injective
#print axioms DecidingAbstractFreeness.binaryHomogEmbed_injective

#check @DecidingAbstractFreeness.RawPoly.mapAlph
#print axioms DecidingAbstractFreeness.RawPoly.mapAlph

#check @DecidingAbstractFreeness.adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq
#print axioms DecidingAbstractFreeness.adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq

-- §4: Hermite normal form, least-degree element and decision correctness
#check @DecidingAbstractFreeness.stabHNF
#print axioms DecidingAbstractFreeness.stabHNF

#check @DecidingAbstractFreeness.stabHNF_coord_mem_iff
#print axioms DecidingAbstractFreeness.stabHNF_coord_mem_iff

#check @DecidingAbstractFreeness.stabHNF_list_mem_iff
#print axioms DecidingAbstractFreeness.stabHNF_list_mem_iff

#check @DecidingAbstractFreeness.minMonicRel
#print axioms DecidingAbstractFreeness.minMonicRel

#check @DecidingAbstractFreeness.minMonicRel_spec
#print axioms DecidingAbstractFreeness.minMonicRel_spec

#check @DecidingAbstractFreeness.inAdjoinPoly
#print axioms DecidingAbstractFreeness.inAdjoinPoly

#check @DecidingAbstractFreeness.inAdjoinPoly_eq_true_iff
#print axioms DecidingAbstractFreeness.inAdjoinPoly_eq_true_iff

#check @DecidingAbstractFreeness.unaryFreeDecider
#print axioms DecidingAbstractFreeness.unaryFreeDecider

#check @DecidingAbstractFreeness.unaryFreeDeciderSome
#print axioms DecidingAbstractFreeness.unaryFreeDeciderSome

#check @DecidingAbstractFreeness.computable_unaryFreeDecider
#print axioms DecidingAbstractFreeness.computable_unaryFreeDecider

#check @DecidingAbstractFreeness.unaryFreeDecider_iff
#print axioms DecidingAbstractFreeness.unaryFreeDecider_iff
