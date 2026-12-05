import BoundedCodeFactors

/-!
# Verification Audit for `BoundedCodeFactors`

Comprehensive statement-signature (`#check`) and transitive-axiom (`#print axioms`) audit
across all sections of *Bounded nondense factorization of maximal codes* (combined draft,
Sections 1–7 and Appendix A).
-/

-- === 1. Foundation (`Core.lean`, `RationalSeries.lean`, `WeightedMass.lean`, `ThinMass.lean`) ===
#check BoundedCodeFactors.wsMul_assoc
#check BoundedCodeFactors.wsOne_sub_wsMul_wsStar
#check BoundedCodeFactors.wsStar_wsMul_wsOne_sub
#check BoundedCodeFactors.wsStar_wsChar_of_isCode
#check BoundedCodeFactors.isBoundedComplex_of_isBoundedInt
#check BoundedCodeFactors.no_rat_factors_of_no_complex_factors
#check BoundedCodeFactors.isRationalSeries_wsChar_of_isRegular
#check BoundedCodeFactors.isRationalSeries_add
#check BoundedCodeFactors.isRationalSeries_sub
#check BoundedCodeFactors.isRationalSeries_wsMul
#check BoundedCodeFactors.isRationalSeries_wsStar
#check BoundedCodeFactors.weighted_kraft_mcmillan
#check BoundedCodeFactors.weightedLangMass_eq_one_of_isCode_wordMonoid_top
#check BoundedCodeFactors.isMaximalCode_of_isCode_weightedLangMass_eq_one
#check BoundedCodeFactors.weightedLangMass_eq_langMass_image
#check BoundedCodeFactors.IsMaximalCode.factor_complete
#check BoundedCodeFactors.kraft_mcmillan
#check BoundedCodeFactors.hasFiniteMass_of_isThin
#check BoundedCodeFactors.isThin_of_isRegular_hasFiniteMass
#check BoundedCodeFactors.isThin_of_isCode_isRegular
#check BoundedCodeFactors.isThin_suff_of_isCode_isRegular

#print axioms BoundedCodeFactors.wsMul_assoc
#print axioms BoundedCodeFactors.wsOne_sub_wsMul_wsStar
#print axioms BoundedCodeFactors.wsStar_wsMul_wsOne_sub
#print axioms BoundedCodeFactors.wsStar_wsChar_of_isCode
#print axioms BoundedCodeFactors.no_rat_factors_of_no_complex_factors
#print axioms BoundedCodeFactors.isRationalSeries_wsChar_of_isRegular
#print axioms BoundedCodeFactors.isRationalSeries_wsMul
#print axioms BoundedCodeFactors.isRationalSeries_wsStar
#print axioms BoundedCodeFactors.weighted_kraft_mcmillan
#print axioms BoundedCodeFactors.weightedLangMass_eq_one_of_isCode_wordMonoid_top
#print axioms BoundedCodeFactors.isMaximalCode_of_isCode_weightedLangMass_eq_one
#print axioms BoundedCodeFactors.weightedLangMass_eq_langMass_image
#print axioms BoundedCodeFactors.IsMaximalCode.factor_complete
#print axioms BoundedCodeFactors.hasFiniteMass_of_isThin
#print axioms BoundedCodeFactors.isThin_of_isRegular_hasFiniteMass

-- === 2. Tagged Code & Four-Letter Counterexample (§§2–3) ===
#check BoundedCodeFactors.taggedJI_unambiguous
#check BoundedCodeFactors.taggedSourceCode_isCode
#check BoundedCodeFactors.taggedCode_isCode
#check BoundedCodeFactors.taggedCode_isThin
#check BoundedCodeFactors.taggedCode_weightedLangMass_eq_one
#check BoundedCodeFactors.taggedCode_isMaximalCode
#check BoundedCodeFactors.taggedCode_infinite
#check BoundedCodeFactors.taggedCode_not_isRegular
#check BoundedCodeFactors.truncTaggedCode_isRegular
#check BoundedCodeFactors.shortlexPosDecode_ne_nil
#check BoundedCodeFactors.shortlexPosEncode_shortlexPosDecode
#check BoundedCodeFactors.shortlexPosDecode_shortlexPosEncode
#check BoundedCodeFactors.shortlexPosEncode_injOn
#check BoundedCodeFactors.forced_boundary_identity
#check BoundedCodeFactors.forced_boundary_const_and_cut_bounds
#check BoundedCodeFactors.sum_norm_le_four_mul_of_nonempty_subsum_le
#check BoundedCodeFactors.fourLetter_slice_equation
#check BoundedCodeFactors.theorem_1_fourLetter_math
#check BoundedCodeFactors.fourLetter_no_rat_factors
#check BoundedCodeFactors.fourLetter_truncation_tradeoff

#print axioms BoundedCodeFactors.taggedJI_unambiguous
#print axioms BoundedCodeFactors.taggedCode_weightedLangMass_eq_one
#print axioms BoundedCodeFactors.taggedCode_isMaximalCode
#print axioms BoundedCodeFactors.taggedCode_not_isRegular
#print axioms BoundedCodeFactors.truncTaggedCode_isRegular
#print axioms BoundedCodeFactors.forced_boundary_const_and_cut_bounds
#print axioms BoundedCodeFactors.fourLetter_slice_equation
#print axioms BoundedCodeFactors.theorem_1_fourLetter_math
#print axioms BoundedCodeFactors.fourLetter_no_rat_factors
#print axioms BoundedCodeFactors.fourLetter_truncation_tradeoff

-- === 3. Binary Extension (§4) ===
#check BoundedCodeFactors.binaryCode_isCode
#check BoundedCodeFactors.binaryCode_isThin
#check BoundedCodeFactors.binaryCode_isMaximalCode
#check BoundedCodeFactors.binaryCode_infinite
#check BoundedCodeFactors.binaryCode_not_isRegular
#check BoundedCodeFactors.binary_slice_equation
#check BoundedCodeFactors.theorem_1_binary_math
#check BoundedCodeFactors.binary_no_rat_factors
#check BoundedCodeFactors.binary_truncation_tradeoff

#print axioms BoundedCodeFactors.binaryCode_isCode
#print axioms BoundedCodeFactors.binaryCode_isThin
#print axioms BoundedCodeFactors.binaryCode_isMaximalCode
#print axioms BoundedCodeFactors.binaryCode_infinite
#print axioms BoundedCodeFactors.binaryCode_not_isRegular
#print axioms BoundedCodeFactors.binary_slice_equation
#print axioms BoundedCodeFactors.theorem_1_binary_math
#print axioms BoundedCodeFactors.binary_no_rat_factors
#print axioms BoundedCodeFactors.binary_truncation_tradeoff

-- === 4. Polynomial-Time Decidability & Complete Theorem 1 ===
#check BoundedCodeFactors.IsPolyTimeDecidable
#check BoundedCodeFactors.decFourLetter_iff
#check BoundedCodeFactors.fourLetterFinTM2
#check BoundedCodeFactors.fourLetterTM2Poly
#check BoundedCodeFactors.fourLetterCode_isPolyTimeDecidable
#check BoundedCodeFactors.theorem_1_fourLetter_complete
#check BoundedCodeFactors.decodeHMap4_iff
#check BoundedCodeFactors.decBinary_iff
#check BoundedCodeFactors.binaryFinTM2
#check BoundedCodeFactors.binaryTM2Poly
#check BoundedCodeFactors.binaryCode_isPolyTimeDecidable
#check BoundedCodeFactors.theorem_1_binary_complete
#check BoundedCodeFactors.theorem_1_combined_complete

#print axioms BoundedCodeFactors.decFourLetter_iff
#print axioms BoundedCodeFactors.fourLetterTM2Poly
#print axioms BoundedCodeFactors.fourLetterCode_isPolyTimeDecidable
#print axioms BoundedCodeFactors.theorem_1_fourLetter_complete
#print axioms BoundedCodeFactors.decodeHMap4_iff
#print axioms BoundedCodeFactors.decBinary_iff
#print axioms BoundedCodeFactors.binaryTM2Poly
#print axioms BoundedCodeFactors.binaryCode_isPolyTimeDecidable
#print axioms BoundedCodeFactors.theorem_1_binary_complete
#print axioms BoundedCodeFactors.theorem_1_combined_complete

-- === 5. Regular Maximal Codes (§5, Theorem 2) ===
#check BoundedCodeFactors.PartialDFA.accepts_ofDFA
#check BoundedCodeFactors.PartialDFA.accepts_toDFA
#check BoundedCodeFactors.suffBoundary_isSuffixCode
#check BoundedCodeFactors.suffBoundary_isRegular
#check BoundedCodeFactors.suffix_factorization_identity
#check BoundedCodeFactors.suffix_Q_coeff_bounds
#check BoundedCodeFactors.suffix_P_isThin
#check BoundedCodeFactors.suffix_Q_isThin_and_isRegular
#check BoundedCodeFactors.theorem_2_regular_maximal_code_factorization
#check BoundedCodeFactors.theorem_2_exists

#print axioms BoundedCodeFactors.PartialDFA.accepts_ofDFA
#print axioms BoundedCodeFactors.PartialDFA.accepts_toDFA
#print axioms BoundedCodeFactors.suffix_factorization_identity
#print axioms BoundedCodeFactors.suffix_Q_coeff_bounds
#print axioms BoundedCodeFactors.suffix_P_isThin
#print axioms BoundedCodeFactors.suffix_Q_isThin_and_isRegular
#print axioms BoundedCodeFactors.theorem_2_regular_maximal_code_factorization
#print axioms BoundedCodeFactors.theorem_2_exists

-- === 6. Converse Characterization (§6, Proposition 4) ===
#check BoundedCodeFactors.converse_code_and_thin
#check BoundedCodeFactors.isRegular_of_isRationalSeries_wsChar
#check BoundedCodeFactors.proposition_4_converse

#print axioms BoundedCodeFactors.converse_code_and_thin
#print axioms BoundedCodeFactors.isRegular_of_isRationalSeries_wsChar
#print axioms BoundedCodeFactors.proposition_4_converse

-- === 7. Classical Factors & Unbounded Example (§1 Remarks & §7) ===
#check BoundedCodeFactors.unary_maximal_code_eq_singleton
#check BoundedCodeFactors.unary_singleton_factorization
#check BoundedCodeFactors.maximal_prefix_code_factorization
#check BoundedCodeFactors.maximal_suffix_code_factorization
#check BoundedCodeFactors.bifix_tower_identity
#check BoundedCodeFactors.A3_context_factorization
#check BoundedCodeFactors.P3_not_isBoundedInt
#check BoundedCodeFactors.P3_not_isBoundedComplex
#check BoundedCodeFactors.P3_not_isThin

#print axioms BoundedCodeFactors.unary_maximal_code_eq_singleton
#print axioms BoundedCodeFactors.unary_singleton_factorization
#print axioms BoundedCodeFactors.maximal_prefix_code_factorization
#print axioms BoundedCodeFactors.maximal_suffix_code_factorization
#print axioms BoundedCodeFactors.bifix_tower_identity
#print axioms BoundedCodeFactors.A3_context_factorization
#print axioms BoundedCodeFactors.P3_not_isBoundedInt
#print axioms BoundedCodeFactors.P3_not_isBoundedComplex
#print axioms BoundedCodeFactors.P3_not_isThin

-- === 8. Appendix A (Second Binary Code on Powers of Zero) ===
#check BoundedCodeFactors.rotationBinaryCode_isCode
#check BoundedCodeFactors.rotationBinaryCode_isThin
#check BoundedCodeFactors.rotationBinaryCode_isMaximalCode
#check BoundedCodeFactors.rotationBinaryCode_infinite
#check BoundedCodeFactors.rotationBinaryCode_not_isRegular
#check BoundedCodeFactors.unary_clique_bounds_and_convolution
#check BoundedCodeFactors.rotationBinaryCode_no_bounded_thin_factors
#check BoundedCodeFactors.rotationBinaryCode_no_rat_factors
#check BoundedCodeFactors.rotation_counterexample_math
#check BoundedCodeFactors.rotation_truncation_nat_log_tradeoff
#check BoundedCodeFactors.rotation_truncation_log_tradeoff

#print axioms BoundedCodeFactors.rotationBinaryCode_isCode
#print axioms BoundedCodeFactors.rotationBinaryCode_isThin
#print axioms BoundedCodeFactors.rotationBinaryCode_isMaximalCode
#print axioms BoundedCodeFactors.rotationBinaryCode_infinite
#print axioms BoundedCodeFactors.rotationBinaryCode_not_isRegular
#print axioms BoundedCodeFactors.unary_clique_bounds_and_convolution
#print axioms BoundedCodeFactors.rotationBinaryCode_no_bounded_thin_factors
#print axioms BoundedCodeFactors.rotationBinaryCode_no_rat_factors
#print axioms BoundedCodeFactors.rotation_counterexample_math
#print axioms BoundedCodeFactors.rotation_truncation_nat_log_tradeoff
#print axioms BoundedCodeFactors.rotation_truncation_log_tradeoff
