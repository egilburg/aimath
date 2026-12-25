module

public import Solution

@[expose] public section

set_option autoImplicit false
set_option pp.funBinderTypes true
set_option pp.universes true

/-!
# Verification Audit — `DecidingAbstractFreeness` and `DecidingAbstractFreenessPalomar`

Prints exact compiler-rendered theorem signatures (`#check`) and transitive axiom
footprints (`#print axioms`) for all 40 original `r4` library audit declarations in
`DecidingAbstractFreeness` plus all 10 Comparator endpoints in
`DecidingAbstractFreenessPalomar` (50 transitive axiom checks total).

Note on section numbering: in the rendered PDF, Section 1 is *Document status and
AI disclosure*, so the numbered mathematical sections are Sections 2–5 and the Appendix.

Expected axioms for every declaration: strictly a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

open DecidingAbstractFreeness

-- Section 2: Main Theorem & Exact Equivalences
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

-- Section 3: Cycles and Abstract Freeness (Lemma)
#check @DecidingAbstractFreeness.quadratic_rewrite_criterion
#print axioms DecidingAbstractFreeness.quadratic_rewrite_criterion

#check @DecidingAbstractFreeness.quadratic_rewrite_displayed_freeBasis
#print axioms DecidingAbstractFreeness.quadratic_rewrite_displayed_freeBasis

#check @DecidingAbstractFreeness.oneCell_acyclic_necessary
#print axioms DecidingAbstractFreeness.oneCell_acyclic_necessary

-- Section 4 & Appendix: Post Correspondence, 12-Marker Compilation, and |A| ≥ 2 Embedding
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

#check @DecidingAbstractFreeness.binaryHomogEmbed_injective
#print axioms DecidingAbstractFreeness.binaryHomogEmbed_injective

#check @DecidingAbstractFreeness.RawPoly.mapAlph
#print axioms DecidingAbstractFreeness.RawPoly.mapAlph

#check @DecidingAbstractFreeness.adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq
#print axioms DecidingAbstractFreeness.adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq

-- Section 5: Decision on One Ambient Letter (Unary Algorithm)
#check @DecidingAbstractFreeness.decidable_free_one_letter
#print axioms DecidingAbstractFreeness.decidable_free_one_letter

#check @DecidingAbstractFreeness.decidable_free_of_card_eq_one
#print axioms DecidingAbstractFreeness.decidable_free_of_card_eq_one

#check @DecidingAbstractFreeness.decidable_free_ring_of_card_eq_one
#print axioms DecidingAbstractFreeness.decidable_free_ring_of_card_eq_one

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

-- Comparator Endpoints (`DecidingAbstractFreenessPalomar`)
#check @DecidingAbstractFreenessPalomar.main_theorem
#print axioms DecidingAbstractFreenessPalomar.main_theorem

#check @DecidingAbstractFreenessPalomar.main_f2_concrete
#print axioms DecidingAbstractFreenessPalomar.main_f2_concrete

#check @DecidingAbstractFreenessPalomar.main_rat_concrete
#print axioms DecidingAbstractFreenessPalomar.main_rat_concrete

#check @DecidingAbstractFreenessPalomar.ring_iso_iff_alg_iso
#print axioms DecidingAbstractFreenessPalomar.ring_iso_iff_alg_iso

#check @DecidingAbstractFreenessPalomar.example_x_xSq_free
#print axioms DecidingAbstractFreenessPalomar.example_x_xSq_free

#check @DecidingAbstractFreenessPalomar.cycle_criterion_lemma
#print axioms DecidingAbstractFreenessPalomar.cycle_criterion_lemma

#check @DecidingAbstractFreenessPalomar.one_cell_acyclic_necessary
#print axioms DecidingAbstractFreenessPalomar.one_cell_acyclic_necessary

#check @DecidingAbstractFreenessPalomar.binary_pcp_undecidable
#print axioms DecidingAbstractFreenessPalomar.binary_pcp_undecidable

#check @DecidingAbstractFreenessPalomar.pcp12_verifier_and_reduction
#print axioms DecidingAbstractFreenessPalomar.pcp12_verifier_and_reduction

#check @DecidingAbstractFreenessPalomar.pcp_homog_reduction_of_two_le_card
#print axioms DecidingAbstractFreenessPalomar.pcp_homog_reduction_of_two_le_card
