module

public import Solution
public import Mathlib.Data.Nat.Size

@[expose] public section

set_option autoImplicit false
set_option pp.funBinderTypes true
set_option pp.universes true

/-!
# Verification Audit — `DecidingAbstractFreenessFull` and `AbstractFreenessFullPalomar`

Prints exact compiler-rendered theorem signatures (`#check`) and transitive axiom
footprints (`#print axioms`) for:
- all 174 original `r4` library audit declarations in `DecidingAbstractFreenessFull`,
- the 3 additional concrete fixture endpoints from `r4`'s `StatementCheck.lean`
  (`core_path_coordinate`, `affine_closing_slot`, `affine_coefficient_bit_length`), and
- all 16 Comparator endpoints in `AbstractFreenessFullPalomar` (193 transitive axiom checks total).

Note on section numbering: in the rendered PDF, Section 1 is *Document status and
AI disclosure*, so numbered mathematical Sections 1–7 appear as Sections 2–8
(Appendices A–C unchanged).

Expected axioms for every declaration: strictly a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

open DecidingAbstractFreenessFull

-- §1 BPR Ring-iso vs K-alg-iso, Finite Basis & Effective Fields
#check @DecidingAbstractFreenessFull.isFreeRingSubalgebra_iff_isFreeAlgSubalgebra
#print axioms DecidingAbstractFreenessFull.isFreeRingSubalgebra_iff_isFreeAlgSubalgebra

#check @DecidingAbstractFreenessFull.isFreeAlgSubalgebra_iff_exists_fin_basis
#print axioms DecidingAbstractFreenessFull.isFreeAlgSubalgebra_iff_exists_fin_basis

#check @DecidingAbstractFreenessFull.instEffectiveFieldRat
#print axioms DecidingAbstractFreenessFull.instEffectiveFieldRat

#check @DecidingAbstractFreenessFull.instEffectiveFieldFintype
#print axioms DecidingAbstractFreenessFull.instEffectiveFieldFintype

#check @DecidingAbstractFreenessFull.example_x_xSq_free
#print axioms DecidingAbstractFreenessFull.example_x_xSq_free

-- §1 / §2 Weighted & Quadratic Rewrite Criteria (Proposition 3)
#check @DecidingAbstractFreenessFull.quadratic_rewrite_criterion
#print axioms DecidingAbstractFreenessFull.quadratic_rewrite_criterion

#check @DecidingAbstractFreenessFull.quadratic_rewrite_displayed_freeBasis
#print axioms DecidingAbstractFreenessFull.quadratic_rewrite_displayed_freeBasis

#check @DecidingAbstractFreenessFull.weighted_rewrite_criterion
#print axioms DecidingAbstractFreenessFull.weighted_rewrite_criterion

#check @DecidingAbstractFreenessFull.weighted_rewrite_displayed_freeBasis
#print axioms DecidingAbstractFreenessFull.weighted_rewrite_displayed_freeBasis

#check @DecidingAbstractFreenessFull.oneCell_acyclic_necessary
#print axioms DecidingAbstractFreenessFull.oneCell_acyclic_necessary

-- §3 & Appendix A: PCP, Theorem 1(1), Theorem 1(2) degree ≤ 1 & codim 12, Corollary 4
#check @DecidingAbstractFreenessFull.not_computablePred_hasBinaryPCPSolution
#print axioms DecidingAbstractFreenessFull.not_computablePred_hasBinaryPCPSolution

#check @DecidingAbstractFreenessFull.exists_undecidable_counterMachine
#print axioms DecidingAbstractFreenessFull.exists_undecidable_counterMachine

#check @DecidingAbstractFreenessFull.pcpVerifier_cycle_iff_pcp
#print axioms DecidingAbstractFreenessFull.pcpVerifier_cycle_iff_pcp

#check @DecidingAbstractFreenessFull.pcp12ToQuadBinom_spec
#print axioms DecidingAbstractFreenessFull.pcp12ToQuadBinom_spec

#check @DecidingAbstractFreenessFull.undecidable_free_varAlph_quadBinom_codim12
#print axioms DecidingAbstractFreenessFull.undecidable_free_varAlph_quadBinom_codim12

#check @DecidingAbstractFreenessFull.undecidable_free_varAlph_quadBinom
#print axioms DecidingAbstractFreenessFull.undecidable_free_varAlph_quadBinom

#check @DecidingAbstractFreenessFull.free_of_deg_le_one
#print axioms DecidingAbstractFreenessFull.free_of_deg_le_one

#check @DecidingAbstractFreenessFull.undecidable_free_two_letter_signedWordPairs
#print axioms DecidingAbstractFreenessFull.undecidable_free_two_letter_signedWordPairs

#check @DecidingAbstractFreenessFull.undecidable_free_two_letter
#print axioms DecidingAbstractFreenessFull.undecidable_free_two_letter

#check @DecidingAbstractFreenessFull.undecidable_free_ring_two_letter
#print axioms DecidingAbstractFreenessFull.undecidable_free_ring_two_letter

#check @DecidingAbstractFreenessFull.no_computable_relation_degree_bound_binary
#print axioms DecidingAbstractFreenessFull.no_computable_relation_degree_bound_binary

#check @DecidingAbstractFreenessFull.no_computable_relation_degree_bound_quad
#print axioms DecidingAbstractFreenessFull.no_computable_relation_degree_bound_quad

#check @DecidingAbstractFreenessFull.pcp_nonfree_not_fp
#print axioms DecidingAbstractFreenessFull.pcp_nonfree_not_fp

-- §4 & Appendix C: Unary Algorithm, Binary Degree ≤ 2, Codim-1 Quadratic, & Binary Quadratic Classification
#check @DecidingAbstractFreenessFull.decidable_free_one_letter
#print axioms DecidingAbstractFreenessFull.decidable_free_one_letter

#check @DecidingAbstractFreenessFull.decidable_free_ring_one_letter
#print axioms DecidingAbstractFreenessFull.decidable_free_ring_one_letter

-- §4 and Appendix C: The unary implementation and its module and least-degree tests
#check @DecidingAbstractFreenessFull.unaryFreeDecider
#print axioms DecidingAbstractFreenessFull.unaryFreeDecider

#check @DecidingAbstractFreenessFull.unaryFreeDeciderSome
#print axioms DecidingAbstractFreenessFull.unaryFreeDeciderSome

#check @DecidingAbstractFreenessFull.computable_unaryFreeDecider
#print axioms DecidingAbstractFreenessFull.computable_unaryFreeDecider

#check @DecidingAbstractFreenessFull.unaryFreeDecider_iff
#print axioms DecidingAbstractFreenessFull.unaryFreeDecider_iff

#check @DecidingAbstractFreenessFull.stabHNF
#print axioms DecidingAbstractFreenessFull.stabHNF

#check @DecidingAbstractFreenessFull.stabHNF_coord_mem_iff
#print axioms DecidingAbstractFreenessFull.stabHNF_coord_mem_iff

#check @DecidingAbstractFreenessFull.stabHNF_list_mem_iff
#print axioms DecidingAbstractFreenessFull.stabHNF_list_mem_iff

#check @DecidingAbstractFreenessFull.minMonicRel
#print axioms DecidingAbstractFreenessFull.minMonicRel

#check @DecidingAbstractFreenessFull.minMonicRel_spec
#print axioms DecidingAbstractFreenessFull.minMonicRel_spec

#check @DecidingAbstractFreenessFull.inAdjoinPoly
#print axioms DecidingAbstractFreenessFull.inAdjoinPoly

#check @DecidingAbstractFreenessFull.inAdjoinPoly_eq_true_iff
#print axioms DecidingAbstractFreenessFull.inAdjoinPoly_eq_true_iff

#check @DecidingAbstractFreenessFull.computable_decider_deg_two_two_letter
#print axioms DecidingAbstractFreenessFull.computable_decider_deg_two_two_letter

#check @DecidingAbstractFreenessFull.decidable_deg_two_two_letter
#print axioms DecidingAbstractFreenessFull.decidable_deg_two_two_letter

#check @DecidingAbstractFreenessFull.filteredHilbertSeries_eq_hilbertSeries_of_homog
#print axioms DecidingAbstractFreenessFull.filteredHilbertSeries_eq_hilbertSeries_of_homog

#check @DecidingAbstractFreenessFull.computable_decider_quad_codim_le_one
#print axioms DecidingAbstractFreenessFull.computable_decider_quad_codim_le_one

#check @DecidingAbstractFreenessFull.codimOne_free_filteredHilbertSeries
#print axioms DecidingAbstractFreenessFull.codimOne_free_filteredHilbertSeries

#check @DecidingAbstractFreenessFull.binary_quad_classification_with_free_basis
#print axioms DecidingAbstractFreenessFull.binary_quad_classification_with_free_basis

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.adjoin_eq
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.adjoin_eq

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.lift_injective
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.lift_injective

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.generator_degree
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.generator_degree

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.generator_counts
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.generator_counts

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.filtration
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.filtration

#check @DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.hilbert_series
#print axioms DecidingAbstractFreenessFull.BinaryQuadraticFreeBasis.hilbert_series

#check @DecidingAbstractFreenessFull.polyDeg_lift_le_iff_of_leadWord_flatten_injective
#print axioms DecidingAbstractFreenessFull.polyDeg_lift_le_iff_of_leadWord_flatten_injective

#check @DecidingAbstractFreenessFull.binary_quad_classification
#print axioms DecidingAbstractFreenessFull.binary_quad_classification

#check @DecidingAbstractFreenessFull.rational_filteredHilbert_deg_two_two_letter
#print axioms DecidingAbstractFreenessFull.rational_filteredHilbert_deg_two_two_letter

#check @DecidingAbstractFreenessFull.computable_decider_fp_deg_two_two_letter
#print axioms DecidingAbstractFreenessFull.computable_decider_fp_deg_two_two_letter

#check @DecidingAbstractFreenessFull.decidable_fp_deg_two_two_letter
#print axioms DecidingAbstractFreenessFull.decidable_fp_deg_two_two_letter

#check @DecidingAbstractFreenessFull.monomial_four_gen_nonfp_rational
#print axioms DecidingAbstractFreenessFull.monomial_four_gen_nonfp_rational

-- §5 & Appendix B: Fixed Degree Bounds, Field Dichotomy, Finite Extensions, & Π⁰₁-Completeness
#check @DecidingAbstractFreenessFull.undecidable_bounded_deg_infinite_order
#print axioms DecidingAbstractFreenessFull.undecidable_bounded_deg_infinite_order

#check @DecidingAbstractFreenessFull.undecidable_bounded_deg_charZero_affine
#print axioms DecidingAbstractFreenessFull.undecidable_bounded_deg_charZero_affine

#check @DecidingAbstractFreenessFull.effective_minpoly_seq
#print axioms DecidingAbstractFreenessFull.effective_minpoly_seq

#check @DecidingAbstractFreenessFull.undecidable_bounded_deg_algebraic_charP
#print axioms DecidingAbstractFreenessFull.undecidable_bounded_deg_algebraic_charP

#check @DecidingAbstractFreenessFull.undecidable_bounded_deg_of_infinite
#print axioms DecidingAbstractFreenessFull.undecidable_bounded_deg_of_infinite

#check @DecidingAbstractFreenessFull.decidable_bounded_deg_of_fintype
#print axioms DecidingAbstractFreenessFull.decidable_bounded_deg_of_fintype

#check @DecidingAbstractFreenessFull.undecidable_uniform_finExt_bounded_deg
#print axioms DecidingAbstractFreenessFull.undecidable_uniform_finExt_bounded_deg

#check @DecidingAbstractFreenessFull.bounded_deg_nonfree_not_fp
#print axioms DecidingAbstractFreenessFull.bounded_deg_nonfree_not_fp

#check @DecidingAbstractFreenessFull.uniform_finExt_nonfree_not_fp
#print axioms DecidingAbstractFreenessFull.uniform_finExt_nonfree_not_fp

#check @DecidingAbstractFreenessFull.free_varAlph_homog_isPi01
#print axioms DecidingAbstractFreenessFull.free_varAlph_homog_isPi01

#check @DecidingAbstractFreenessFull.pi01_complete_free_varAlph_quadBinom_codim12
#print axioms DecidingAbstractFreenessFull.pi01_complete_free_varAlph_quadBinom_codim12

#check @DecidingAbstractFreenessFull.pi01_complete_free_two_letter_homog
#print axioms DecidingAbstractFreenessFull.pi01_complete_free_two_letter_homog

#check @DecidingAbstractFreenessFull.pi01_complete_free_bounded_deg_infinite
#print axioms DecidingAbstractFreenessFull.pi01_complete_free_bounded_deg_infinite

#check @DecidingAbstractFreenessFull.pi01_complete_free_uniform_finExt
#print axioms DecidingAbstractFreenessFull.pi01_complete_free_uniform_finExt

-- §6: Core Relations, Reciprocal Hilbert Series (Proposition 5), & 4-Rule Example
#check @DecidingAbstractFreenessFull.weighted_cycle_relation_lower_bound
#print axioms DecidingAbstractFreenessFull.weighted_cycle_relation_lower_bound

#check @DecidingAbstractFreenessFull.weighted_cycle_minimal_relations_realization
#print axioms DecidingAbstractFreenessFull.weighted_cycle_minimal_relations_realization

#check @DecidingAbstractFreenessFull.weighted_fp_iff_finite_nonzero_cycles
#print axioms DecidingAbstractFreenessFull.weighted_fp_iff_finite_nonzero_cycles

#check @DecidingAbstractFreenessFull.weighted_reciprocal_hilbertSeries
#print axioms DecidingAbstractFreenessFull.weighted_reciprocal_hilbertSeries

#check @DecidingAbstractFreenessFull.fourRuleExample_properties
#print axioms DecidingAbstractFreenessFull.fourRuleExample_properties

-- §7 & Theorem 2: Gap Transcendence, Σ⁰₂-Completeness of FP/Rationality/Algebraicity + Separation
#check @DecidingAbstractFreenessFull.transcendental_of_infinite_support_arbitrarily_long_zero_gaps
#print axioms DecidingAbstractFreenessFull.transcendental_of_infinite_support_arbitrarily_long_zero_gaps

#check @DecidingAbstractFreenessFull.finCodeDomain_sigma02_complete
#print axioms DecidingAbstractFreenessFull.finCodeDomain_sigma02_complete

#check @DecidingAbstractFreenessFull.fp_varAlph_homog_isSigma02
#print axioms DecidingAbstractFreenessFull.fp_varAlph_homog_isSigma02

#check @DecidingAbstractFreenessFull.ratHilbert_varAlph_homog_isSigma02
#print axioms DecidingAbstractFreenessFull.ratHilbert_varAlph_homog_isSigma02

#check @DecidingAbstractFreenessFull.algHilbert_varAlph_homog_isSigma02
#print axioms DecidingAbstractFreenessFull.algHilbert_varAlph_homog_isSigma02

#check @DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_homog
#print axioms DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_homog

#check @DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_homog
#print axioms DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_homog

#check @DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_homog
#print axioms DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_homog

#check @DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_quadBinom
#print axioms DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_quadBinom

#check @DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_quadBinom
#print axioms DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_quadBinom

#check @DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_quadBinom
#print axioms DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_quadBinom

#check @DecidingAbstractFreenessFull.sigma02_sep_varAlph_quadBinom_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_sep_varAlph_quadBinom_nonfree_promised

#check @DecidingAbstractFreenessFull.sigma02_hard_fp_varAlph_quadBinom_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_hard_fp_varAlph_quadBinom_nonfree_promised

#check @DecidingAbstractFreenessFull.sigma02_complete_fp_two_letter_homog
#print axioms DecidingAbstractFreenessFull.sigma02_complete_fp_two_letter_homog

#check @DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_two_letter_homog
#print axioms DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_two_letter_homog

#check @DecidingAbstractFreenessFull.sigma02_complete_algHilbert_two_letter_homog
#print axioms DecidingAbstractFreenessFull.sigma02_complete_algHilbert_two_letter_homog

#check @DecidingAbstractFreenessFull.sigma02_sep_two_letter_homog_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_sep_two_letter_homog_nonfree_promised

#check @DecidingAbstractFreenessFull.sigma02_hard_fp_two_letter_homog_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_hard_fp_two_letter_homog_nonfree_promised

#check @DecidingAbstractFreenessFull.full_theorem_two_bounded_deg_infinite
#print axioms DecidingAbstractFreenessFull.full_theorem_two_bounded_deg_infinite

#check @DecidingAbstractFreenessFull.sigma02_complete_fp_bounded_deg_infinite
#print axioms DecidingAbstractFreenessFull.sigma02_complete_fp_bounded_deg_infinite

#check @DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_bounded_deg_infinite
#print axioms DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_bounded_deg_infinite

#check @DecidingAbstractFreenessFull.sigma02_complete_algHilbert_bounded_deg_infinite
#print axioms DecidingAbstractFreenessFull.sigma02_complete_algHilbert_bounded_deg_infinite

#check @DecidingAbstractFreenessFull.sigma02_sep_bounded_deg_infinite_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_sep_bounded_deg_infinite_nonfree_promised

#check @DecidingAbstractFreenessFull.sigma02_hard_fp_bounded_deg_infinite_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_hard_fp_bounded_deg_infinite_nonfree_promised

#check @DecidingAbstractFreenessFull.full_theorem_two_uniform_finExt
#print axioms DecidingAbstractFreenessFull.full_theorem_two_uniform_finExt

#check @DecidingAbstractFreenessFull.sigma02_complete_fp_uniform_finExt
#print axioms DecidingAbstractFreenessFull.sigma02_complete_fp_uniform_finExt

#check @DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_uniform_finExt
#print axioms DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_uniform_finExt

#check @DecidingAbstractFreenessFull.sigma02_complete_algHilbert_uniform_finExt
#print axioms DecidingAbstractFreenessFull.sigma02_complete_algHilbert_uniform_finExt

#check @DecidingAbstractFreenessFull.sigma02_sep_uniform_finExt_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_sep_uniform_finExt_nonfree_promised

#check @DecidingAbstractFreenessFull.sigma02_hard_fp_uniform_finExt_nonfree_promised
#print axioms DecidingAbstractFreenessFull.sigma02_hard_fp_uniform_finExt_nonfree_promised

-- Proposition 5 without a finiteness assumption, and Corollary 4 on the appendix's generators
#check @DecidingAbstractFreenessFull.weighted_cycle_canonical_relations
#print axioms DecidingAbstractFreenessFull.weighted_cycle_canonical_relations

#check @DecidingAbstractFreenessFull.pcp12RelationInput_lift_injective_iff
#print axioms DecidingAbstractFreenessFull.pcp12RelationInput_lift_injective_iff

#check @DecidingAbstractFreenessFull.no_computable_relation_degree_bound_pcp12
#print axioms DecidingAbstractFreenessFull.no_computable_relation_degree_bound_pcp12

#check @DecidingAbstractFreenessFull.no_computable_relation_degree_bound_pcp12_binary
#print axioms DecidingAbstractFreenessFull.no_computable_relation_degree_bound_pcp12_binary

-- §4: Algebraic obstruction for quadratic inputs
#check @DecidingAbstractFreenessFull.kolotov_anti_ideal
#print axioms DecidingAbstractFreenessFull.kolotov_anti_ideal

-- Theorems 1 and 2: Least undecidable binary degree and homogeneous variable alphabets
#check @DecidingAbstractFreenessFull.least_undecidable_degree_ge_three
#print axioms DecidingAbstractFreenessFull.least_undecidable_degree_ge_three

#check @DecidingAbstractFreenessFull.pi01_complete_free_varAlph_homog
#print axioms DecidingAbstractFreenessFull.pi01_complete_free_varAlph_homog

#check @DecidingAbstractFreenessFull.HomogVarAlphBoundedDegInput
#print axioms DecidingAbstractFreenessFull.HomogVarAlphBoundedDegInput

#check @DecidingAbstractFreenessFull.adjoinHomogVarAlphBoundedDeg
#print axioms DecidingAbstractFreenessFull.adjoinHomogVarAlphBoundedDeg

#check @DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_homog_deg2
#print axioms DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_homog_deg2

#check @DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_homog_deg2
#print axioms DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_homog_deg2

#check @DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_homog_deg2
#print axioms DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_homog_deg2

-- §3 and Appendix A: Tape-length lower bound and homogeneous binary encoding
#check @DecidingAbstractFreenessFull.pcp12WRS_cycle_ge_three_cells
#print axioms DecidingAbstractFreenessFull.pcp12WRS_cycle_ge_three_cells

#check @DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_deg_homog
#print axioms DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_deg_homog

#check @DecidingAbstractFreenessFull.computable_pcp12ToSignedTwoLetter
#print axioms DecidingAbstractFreenessFull.computable_pcp12ToSignedTwoLetter

#check @DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_free_iff
#print axioms DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_free_iff

-- §6: Proposition 6 and the three-generator specialization
#check @DecidingAbstractFreenessFull.prop6_oneMarker_presentations
#print axioms DecidingAbstractFreenessFull.prop6_oneMarker_presentations

#check @DecidingAbstractFreenessFull.oneMarker_isFreeAlg_iff
#print axioms DecidingAbstractFreenessFull.oneMarker_isFreeAlg_iff

#check @DecidingAbstractFreenessFull.oneMarker_isFreeRing_iff
#print axioms DecidingAbstractFreenessFull.oneMarker_isFreeRing_iff

#check @DecidingAbstractFreenessFull.oneMarker_isFree_iff
#print axioms DecidingAbstractFreenessFull.oneMarker_isFree_iff

#check @DecidingAbstractFreenessFull.oneMarker_isFinitelyPresented_iff
#print axioms DecidingAbstractFreenessFull.oneMarker_isFinitelyPresented_iff

#check @DecidingAbstractFreenessFull.oneMarkerDisplayedEval_surjective
#print axioms DecidingAbstractFreenessFull.oneMarkerDisplayedEval_surjective

#check @DecidingAbstractFreenessFull.oneMarker_minimal_presentation
#print axioms DecidingAbstractFreenessFull.oneMarker_minimal_presentation

#check @DecidingAbstractFreenessFull.OneMarkerDecomp.basisJ_apply
#print axioms DecidingAbstractFreenessFull.OneMarkerDecomp.basisJ_apply

#check @DecidingAbstractFreenessFull.OneMarkerDecomp.coreQuotMap_basisJ
#print axioms DecidingAbstractFreenessFull.OneMarkerDecomp.coreQuotMap_basisJ

#check @DecidingAbstractFreenessFull.OneMarkerDecomp.bimoduleQuotientEquiv_mkQ
#print axioms DecidingAbstractFreenessFull.OneMarkerDecomp.bimoduleQuotientEquiv_mkQ

#check @DecidingAbstractFreenessFull.oneMarker_wtFilteredHilbertSeries
#print axioms DecidingAbstractFreenessFull.oneMarker_wtFilteredHilbertSeries

#check @DecidingAbstractFreenessFull.oneMarker_filteredHilbertSeries
#print axioms DecidingAbstractFreenessFull.oneMarker_filteredHilbertSeries

#check @DecidingAbstractFreenessFull.oneMarker_filteredHilbertSeries_threeGen_case
#print axioms DecidingAbstractFreenessFull.oneMarker_filteredHilbertSeries_threeGen_case

-- §6: Binary cubic specialization by prefix-code substitution
#check @DecidingAbstractFreenessFull.prop6_binaryCubic_specialization
#print axioms DecidingAbstractFreenessFull.prop6_binaryCubic_specialization

#check @DecidingAbstractFreenessFull.binaryCubicEmbed
#print axioms DecidingAbstractFreenessFull.binaryCubicEmbed

#check @DecidingAbstractFreenessFull.binaryCubicEmbed_inl_zero
#print axioms DecidingAbstractFreenessFull.binaryCubicEmbed_inl_zero

#check @DecidingAbstractFreenessFull.binaryCubicEmbed_inl_one
#print axioms DecidingAbstractFreenessFull.binaryCubicEmbed_inl_one

#check @DecidingAbstractFreenessFull.binaryCubicEmbed_inr
#print axioms DecidingAbstractFreenessFull.binaryCubicEmbed_inr

#check @DecidingAbstractFreenessFull.binaryCubicEmbed_injective
#print axioms DecidingAbstractFreenessFull.binaryCubicEmbed_injective

#check @DecidingAbstractFreenessFull.binaryCubic_mem_polyDeg_le_three
#print axioms DecidingAbstractFreenessFull.binaryCubic_mem_polyDeg_le_three

#check @DecidingAbstractFreenessFull.binaryCubic_isFreeAlg_iff
#print axioms DecidingAbstractFreenessFull.binaryCubic_isFreeAlg_iff

#check @DecidingAbstractFreenessFull.binaryCubic_isFreeRing_iff
#print axioms DecidingAbstractFreenessFull.binaryCubic_isFreeRing_iff

#check @DecidingAbstractFreenessFull.binaryCubic_isFree_iff
#print axioms DecidingAbstractFreenessFull.binaryCubic_isFree_iff

#check @DecidingAbstractFreenessFull.binaryCubic_isFinitelyPresented_iff
#print axioms DecidingAbstractFreenessFull.binaryCubic_isFinitelyPresented_iff

#check @DecidingAbstractFreenessFull.binaryCubicDisplayedEval_surjective
#print axioms DecidingAbstractFreenessFull.binaryCubicDisplayedEval_surjective

#check @DecidingAbstractFreenessFull.binaryCubic_minimal_presentation
#print axioms DecidingAbstractFreenessFull.binaryCubic_minimal_presentation

#check @DecidingAbstractFreenessFull.binaryCubic_filteredHilbertSeries
#print axioms DecidingAbstractFreenessFull.binaryCubic_filteredHilbertSeries

-- §3 and §6: Finite presentability of the exact twelve-marker reduction
#check @DecidingAbstractFreenessFull.pcp12WRS_coreCycle_of_machine
#print axioms DecidingAbstractFreenessFull.pcp12WRS_coreCycle_of_machine

#check @DecidingAbstractFreenessFull.pcp12WRS_infinite_core_cycles
#print axioms DecidingAbstractFreenessFull.pcp12WRS_infinite_core_cycles

#check @DecidingAbstractFreenessFull.pcp12ToQuadBinom_fp_iff
#print axioms DecidingAbstractFreenessFull.pcp12ToQuadBinom_fp_iff

#check @DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_fp_iff
#print axioms DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_fp_iff

-- §4: Displayed binary quadratic exceptional normal forms
#check @DecidingAbstractFreenessFull.exceptional_three_gen_props
#print axioms DecidingAbstractFreenessFull.exceptional_three_gen_props

#check @DecidingAbstractFreenessFull.exceptional_four_gen_props
#print axioms DecidingAbstractFreenessFull.exceptional_four_gen_props

-- §5 and Appendix B: Fixed tables, homogeneous inputs and clocked witnesses
#check @DecidingAbstractFreenessFull.clockedWeight
#print axioms DecidingAbstractFreenessFull.clockedWeight

#check @DecidingAbstractFreenessFull.clockedWeight_ne_resetRewind_L
#print axioms DecidingAbstractFreenessFull.clockedWeight_ne_resetRewind_L

#check @DecidingAbstractFreenessFull.clockWeightRaw
#print axioms DecidingAbstractFreenessFull.clockWeightRaw

#check @DecidingAbstractFreenessFull.clockRuleRaw
#print axioms DecidingAbstractFreenessFull.clockRuleRaw

#check @DecidingAbstractFreenessFull.clockAllRawPolys_length
#print axioms DecidingAbstractFreenessFull.clockAllRawPolys_length

#check @DecidingAbstractFreenessFull.clockAllRawPolys_getElem_lt
#print axioms DecidingAbstractFreenessFull.clockAllRawPolys_getElem_lt

#check @DecidingAbstractFreenessFull.clockAllRawPolys_getElem_ge
#print axioms DecidingAbstractFreenessFull.clockAllRawPolys_getElem_ge

#check @DecidingAbstractFreenessFull.clockAllRawPolys_homog
#print axioms DecidingAbstractFreenessFull.clockAllRawPolys_homog

#check @DecidingAbstractFreenessFull.clockAllRawPolys_algEquiv
#print axioms DecidingAbstractFreenessFull.clockAllRawPolys_algEquiv

#check @DecidingAbstractFreenessFull.clockedVerifier_cycle_sound
#print axioms DecidingAbstractFreenessFull.clockedVerifier_cycle_sound

#check @DecidingAbstractFreenessFull.clockedVerifier_cycle_complete
#print axioms DecidingAbstractFreenessFull.clockedVerifier_cycle_complete

#check @DecidingAbstractFreenessFull.clockedVerifier_not_fp_of_witness
#print axioms DecidingAbstractFreenessFull.clockedVerifier_not_fp_of_witness

#check @DecidingAbstractFreenessFull.undecidable_bounded_deg_infinite_order_homog
#print axioms DecidingAbstractFreenessFull.undecidable_bounded_deg_infinite_order_homog

#check @DecidingAbstractFreenessFull.undecidable_bounded_deg_charZero_affine_homog
#print axioms DecidingAbstractFreenessFull.undecidable_bounded_deg_charZero_affine_homog

#check @DecidingAbstractFreenessFull.homog_bounded_deg_of_infinite
#print axioms DecidingAbstractFreenessFull.homog_bounded_deg_of_infinite

#check @DecidingAbstractFreenessFull.uniform_finExt_core
#print axioms DecidingAbstractFreenessFull.uniform_finExt_core

-- §2 and §6: Cycle flow, exterior contexts and core coefficients
#check @DecidingAbstractFreenessFull.evalHom_edgeSum_eq_zero_iff
#print axioms DecidingAbstractFreenessFull.evalHom_edgeSum_eq_zero_iff

#check @DecidingAbstractFreenessFull.cycleFinsupp_getElem_of_mem_coreEigenspace
#print axioms DecidingAbstractFreenessFull.cycleFinsupp_getElem_of_mem_coreEigenspace

#check @DecidingAbstractFreenessFull.exists_coreCycle_of_isSimpleCycle
#print axioms DecidingAbstractFreenessFull.exists_coreCycle_of_isSimpleCycle

#check @DecidingAbstractFreenessFull.cycleElement_map_wrapEdge
#print axioms DecidingAbstractFreenessFull.cycleElement_map_wrapEdge

#check @DecidingAbstractFreenessFull.coeff_coreCycleSeries
#print axioms DecidingAbstractFreenessFull.coeff_coreCycleSeries

-- Additional concrete fixture endpoints retained from r4 StatementCheck.lean
open scoped Matrix

theorem core_path_coordinate_check {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X} {lam : W →ₗ[K] K}
    (D : OneMarkerDecomp W hW lam) (c : D.CoreIdx) :
    (D.basisJ ([], c, [])).1.1 = D.coreRel c ∧
    D.bimoduleQuotientEquiv (D.bimodQuotMk (D.basisJ ([], c, []))) = Finsupp.single c 1 := by
  constructor
  · simp only [D.basisJ_apply, OneMarkerDecomp.coreBasisEl, evalWord_nil, map_one, one_mul, mul_one]
  · simp only [D.bimoduleQuotientEquiv_mkQ, D.coreQuotMap_basisJ, evalWord_nil, map_one, mul_one]

theorem affine_closing_slot_check (K : Type*) [Field K]
    (M : OneSidedTM (Option Unit)) (m : ℕ) :
    let indexWeight : Unit → Matrix (Fin 2) (Fin 2) K := fun _ => !![1, 1; 0, 1]
    let closingWeight : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 2 - (m : K)]
    let closing : ClockRuleIdx M := Sum.inl ⟨(.resetRewind, .L), by simp [clockedStep]⟩
    let slot := Fintype.card (ClockAlph Unit M.Γ) +
      (Fintype.equivFin (ClockRuleIdx M × Fin 2) (closing, 1)).val
    let Y := clockAllRawPolys M 2 (1 : K) (fun r i j => -clockWeightRaw M indexWeight closingWeight r i j)
    ∃ hslot : slot < Y.length,
      Y[slot]'hslot = encodeRawPolyToBinary (clockVarCard M 2)
        [(clockPatRaw M 2 (clockLhs M closing) 1, 1),
         (clockPatRaw M 2 (clockRhs M closing) 0, 1),
         (clockPatRaw M 2 (clockRhs M closing) 1, (m : K) - 2)] := by
  intro indexWeight closingWeight closing slot Y
  let k := Fintype.equivFin (ClockRuleIdx M × Fin 2) (closing, 1)
  have hslot : slot < Y.length := by
    dsimp only [Y, slot]
    rw [clockAllRawPolys_length]
    exact Nat.add_lt_add_left k.isLt _
  have hsub : slot - Fintype.card (ClockAlph Unit M.Γ) = k.val := by
    dsimp only [slot, k]
    exact Nat.add_sub_cancel_left _ _
  refine ⟨hslot, ?_⟩
  rw [clockAllRawPolys_getElem_ge M 2 (1 : K) _ slot hslot
    (by dsimp only [slot]; omega) (hsub ▸ k.isLt)]
  have hk : (⟨slot - Fintype.card (ClockAlph Unit M.Γ), hsub ▸ k.isLt⟩ :
      Fin (Fintype.card (ClockRuleIdx M × Fin 2))) = k := Fin.ext hsub
  rw [hk]
  simp only [k, Equiv.symm_apply_apply, clockRuleRaw, List.ofFn_succ, List.ofFn_zero]
  simp [closing, clockWeightRaw, clockedWeight, closingWeight, neg_sub]

theorem affine_coefficient_bit_length_check (m : ℕ) :
    Nat.size ((m : ℤ) - 2).natAbs + 1 ≤ Nat.size (m + 2) + 1 := by
  exact Nat.succ_le_succ (Nat.size_le_size (by omega))

#check @core_path_coordinate_check
#print axioms core_path_coordinate_check
#check @affine_closing_slot_check
#print axioms affine_closing_slot_check
#check @affine_coefficient_bit_length_check
#print axioms affine_coefficient_bit_length_check

-- Comparator Endpoints (`AbstractFreenessFullPalomar`)
#check @AbstractFreenessFullPalomar.freeness_endpoint
#print axioms AbstractFreenessFullPalomar.freeness_endpoint

#check @AbstractFreenessFullPalomar.fixed_and_varying_fields
#print axioms AbstractFreenessFullPalomar.fixed_and_varying_fields

#check @AbstractFreenessFullPalomar.pi01_completeness_endpoint
#print axioms AbstractFreenessFullPalomar.pi01_completeness_endpoint

#check @AbstractFreenessFullPalomar.quadratic_growth_endpoint
#print axioms AbstractFreenessFullPalomar.quadratic_growth_endpoint

#check @AbstractFreenessFullPalomar.binary_growth_f2
#print axioms AbstractFreenessFullPalomar.binary_growth_f2

#check @AbstractFreenessFullPalomar.bounded_growth_rat
#print axioms AbstractFreenessFullPalomar.bounded_growth_rat

#check @AbstractFreenessFullPalomar.bounded_growth_varying_extensions
#print axioms AbstractFreenessFullPalomar.bounded_growth_varying_extensions

#check @AbstractFreenessFullPalomar.binary_quadratic_growth_f2
#print axioms AbstractFreenessFullPalomar.binary_quadratic_growth_f2

#check @AbstractFreenessFullPalomar.binary_quadratic_free_basis_rat
#print axioms AbstractFreenessFullPalomar.binary_quadratic_free_basis_rat

#check @AbstractFreenessFullPalomar.weighted_cycle_endpoint
#print axioms AbstractFreenessFullPalomar.weighted_cycle_endpoint

#check @AbstractFreenessFullPalomar.weighted_presentation_endpoint
#print axioms AbstractFreenessFullPalomar.weighted_presentation_endpoint

#check @AbstractFreenessFullPalomar.four_rule_presentation_f2
#print axioms AbstractFreenessFullPalomar.four_rule_presentation_f2

#check @AbstractFreenessFullPalomar.one_marker_endpoint
#print axioms AbstractFreenessFullPalomar.one_marker_endpoint

#check @AbstractFreenessFullPalomar.binary_cubic_endpoint
#print axioms AbstractFreenessFullPalomar.binary_cubic_endpoint

#check @AbstractFreenessFullPalomar.relation_degree_endpoint
#print axioms AbstractFreenessFullPalomar.relation_degree_endpoint

#check @AbstractFreenessFullPalomar.pcp12_presentation_endpoint
#print axioms AbstractFreenessFullPalomar.pcp12_presentation_endpoint
