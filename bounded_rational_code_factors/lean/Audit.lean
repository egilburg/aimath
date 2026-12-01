import BoundedCodeFactors

set_option pp.fullNames true

/-!
# Verification Audit for `BoundedCodeFactors`

Comprehensive type-check (`#check`) and axiom audit (`#print axioms`) across all 5 modules
of `BoundedCodeFactors` (*Bounded nondense factorizations of maximal codes*, r2):
1. `BoundedCodeFactors.Series`
2. `BoundedCodeFactors.Mass`
3. `BoundedCodeFactors.RegularCase`
4. `BoundedCodeFactors.Converse`
5. `BoundedCodeFactors.Counterexample`
-/

-- === 1. `Series.lean` ===
#check BoundedCodeFactors.wsMul_assoc
#check BoundedCodeFactors.wsOne_sub_wsMul_wsStar
#check BoundedCodeFactors.wsStar_wsMul_wsOne_sub
#check BoundedCodeFactors.wsStar_wsChar_of_isCode
#check BoundedCodeFactors.isBoundedComplex_of_isBoundedInt
#check BoundedCodeFactors.isRationalSeries_wsChar_of_isRegular
#check BoundedCodeFactors.isRationalSeries_add
#check BoundedCodeFactors.isRationalSeries_sub
#check BoundedCodeFactors.isRationalSeries_wsMul
#check BoundedCodeFactors.isRationalSeries_wsStar

#print axioms BoundedCodeFactors.wsMul_assoc
#print axioms BoundedCodeFactors.wsOne_sub_wsMul_wsStar
#print axioms BoundedCodeFactors.wsStar_wsMul_wsOne_sub
#print axioms BoundedCodeFactors.wsStar_wsChar_of_isCode
#print axioms BoundedCodeFactors.isBoundedComplex_of_isBoundedInt
#print axioms BoundedCodeFactors.isRationalSeries_wsChar_of_isRegular
#print axioms BoundedCodeFactors.isRationalSeries_add
#print axioms BoundedCodeFactors.isRationalSeries_sub
#print axioms BoundedCodeFactors.isRationalSeries_wsMul
#print axioms BoundedCodeFactors.isRationalSeries_wsStar

-- === 2. `Mass.lean` (Factor Completeness, Kraft-McMillan, Lemma 3) ===
#check BoundedCodeFactors.IsMaximalCode.factor_complete
#check BoundedCodeFactors.kraft_mcmillan
#check BoundedCodeFactors.langMass_wordMonoid_eq_tsum_pow
#check BoundedCodeFactors.langMass_eq_one_of_isCode_wordMonoid_top
#check BoundedCodeFactors.isMaximalCode_of_isCode_langMass_eq_one
#check BoundedCodeFactors.hasFiniteMass_of_isThin
#check BoundedCodeFactors.isThin_of_isRegular_hasFiniteMass
#check BoundedCodeFactors.isRegular_suff_of_isRegular
#check BoundedCodeFactors.isThin_of_isCode_isRegular
#check BoundedCodeFactors.isThin_suff_of_isCode_isRegular

#print axioms BoundedCodeFactors.IsMaximalCode.factor_complete
#print axioms BoundedCodeFactors.kraft_mcmillan
#print axioms BoundedCodeFactors.langMass_wordMonoid_eq_tsum_pow
#print axioms BoundedCodeFactors.langMass_eq_one_of_isCode_wordMonoid_top
#print axioms BoundedCodeFactors.isMaximalCode_of_isCode_langMass_eq_one
#print axioms BoundedCodeFactors.hasFiniteMass_of_isThin
#print axioms BoundedCodeFactors.isThin_of_isRegular_hasFiniteMass
#print axioms BoundedCodeFactors.isRegular_suff_of_isRegular
#print axioms BoundedCodeFactors.isThin_of_isCode_isRegular
#print axioms BoundedCodeFactors.isThin_suff_of_isCode_isRegular

-- === 3. `RegularCase.lean` (Theorem 2) ===
#check BoundedCodeFactors.PartialDFA.accepts_ofDFA
#check BoundedCodeFactors.PartialDFA.accepts_toDFA
#check BoundedCodeFactors.suffBoundary_isSuffixCode
#check BoundedCodeFactors.suffBoundary_isRegular
#check BoundedCodeFactors.one_sub_alpha_wsMul_suffStar
#check BoundedCodeFactors.suffix_factorization_identity
#check BoundedCodeFactors.suffix_Q_coeff_bounds
#check BoundedCodeFactors.suffix_P_isThin
#check BoundedCodeFactors.suffix_Q_isThin_and_isRegular
#check BoundedCodeFactors.theorem_2_regular_maximal_code_factorization
#check BoundedCodeFactors.theorem_2_exists

#print axioms BoundedCodeFactors.PartialDFA.accepts_ofDFA
#print axioms BoundedCodeFactors.PartialDFA.accepts_toDFA
#print axioms BoundedCodeFactors.suffBoundary_isSuffixCode
#print axioms BoundedCodeFactors.suffBoundary_isRegular
#print axioms BoundedCodeFactors.one_sub_alpha_wsMul_suffStar
#print axioms BoundedCodeFactors.suffix_factorization_identity
#print axioms BoundedCodeFactors.suffix_Q_coeff_bounds
#print axioms BoundedCodeFactors.suffix_P_isThin
#print axioms BoundedCodeFactors.suffix_Q_isThin_and_isRegular
#print axioms BoundedCodeFactors.theorem_2_regular_maximal_code_factorization
#print axioms BoundedCodeFactors.theorem_2_exists

-- === 4. `Converse.lean` (Proposition 4) ===
#check BoundedCodeFactors.summable_int_mul_realWordMass_of_isThin
#check BoundedCodeFactors.realMass_eval_eq_one_and_const_mul
#check BoundedCodeFactors.wsChar_univ_eq_Q_mul_wsStar_mul_P
#check BoundedCodeFactors.converse_code_and_thin
#check BoundedCodeFactors.isRegular_of_isRationalSeries_wsChar
#check BoundedCodeFactors.proposition_4_converse

#print axioms BoundedCodeFactors.summable_int_mul_realWordMass_of_isThin
#print axioms BoundedCodeFactors.realMass_eval_eq_one_and_const_mul
#print axioms BoundedCodeFactors.wsChar_univ_eq_Q_mul_wsStar_mul_P
#print axioms BoundedCodeFactors.converse_code_and_thin
#print axioms BoundedCodeFactors.isRegular_of_isRationalSeries_wsChar
#print axioms BoundedCodeFactors.proposition_4_converse

-- === 5. `Counterexample.lean` (Theorem 1 & Truncation Tradeoff) ===
#check BoundedCodeFactors.hMap_injective
#check BoundedCodeFactors.hDict_mass_eq_one
#check BoundedCodeFactors.cliqueIndex_injective
#check BoundedCodeFactors.clique_product_unambiguous
#check BoundedCodeFactors.langMul_taggedJ_taggedI_unambiguous
#check BoundedCodeFactors.taggedSourceCode_isCode
#check BoundedCodeFactors.endpointBinaryCode_isCode
#check BoundedCodeFactors.endpointBinaryCode_isThin
#check BoundedCodeFactors.endpointBinaryCode_isMaximalCode
#check BoundedCodeFactors.endpointBinaryCode_infinite
#check BoundedCodeFactors.endpointBinaryCode_not_isRegular
#check BoundedCodeFactors.truncBinaryCode_isCode
#check BoundedCodeFactors.truncBinaryCode_isMaximalCode
#check BoundedCodeFactors.truncBinaryCode_isRegular
#check BoundedCodeFactors.exists_normalized_factors_of_exists
#check BoundedCodeFactors.slice_equation
#check BoundedCodeFactors.endpoint_slice_inequality
#check BoundedCodeFactors.truncation_tradeoff
#check BoundedCodeFactors.theorem_1_endpoint_counterexample

#print axioms BoundedCodeFactors.hMap_injective
#print axioms BoundedCodeFactors.hDict_mass_eq_one
#print axioms BoundedCodeFactors.cliqueIndex_injective
#print axioms BoundedCodeFactors.clique_product_unambiguous
#print axioms BoundedCodeFactors.langMul_taggedJ_taggedI_unambiguous
#print axioms BoundedCodeFactors.taggedSourceCode_isCode
#print axioms BoundedCodeFactors.endpointBinaryCode_isCode
#print axioms BoundedCodeFactors.endpointBinaryCode_isThin
#print axioms BoundedCodeFactors.endpointBinaryCode_isMaximalCode
#print axioms BoundedCodeFactors.endpointBinaryCode_infinite
#print axioms BoundedCodeFactors.endpointBinaryCode_not_isRegular
#print axioms BoundedCodeFactors.truncBinaryCode_isCode
#print axioms BoundedCodeFactors.truncBinaryCode_isMaximalCode
#print axioms BoundedCodeFactors.truncBinaryCode_isRegular
#print axioms BoundedCodeFactors.exists_normalized_factors_of_exists
#print axioms BoundedCodeFactors.slice_equation
#print axioms BoundedCodeFactors.endpoint_slice_inequality
#print axioms BoundedCodeFactors.truncation_tradeoff
#print axioms BoundedCodeFactors.theorem_1_endpoint_counterexample

-- === 6. `PolyTime.lean` (Polynomial-Time Decidability & Complete Theorem 1) ===
#check BoundedCodeFactors.shortlexEncode
#check BoundedCodeFactors.shortlexDecode
#check BoundedCodeFactors.shortlexDecode_shortlexEncode
#check BoundedCodeFactors.shortlexEncode_injective
#check BoundedCodeFactors.IsPolyTimeDecidable
#check BoundedCodeFactors.decodeHMap_iff
#check BoundedCodeFactors.decEndpointBinary_iff
#check BoundedCodeFactors.endpointFinTM2
#check BoundedCodeFactors.instFintypeStkAlpha
#check BoundedCodeFactors.mainProg_outputs_in_poly_time
#check BoundedCodeFactors.endpointTM2Poly
#check BoundedCodeFactors.endpointBinaryCode_isPolyTimeDecidable
#check BoundedCodeFactors.theorem_1_complete

#print axioms BoundedCodeFactors.shortlexDecode_shortlexEncode
#print axioms BoundedCodeFactors.shortlexEncode_injective
#print axioms BoundedCodeFactors.decodeHMap_iff
#print axioms BoundedCodeFactors.decEndpointBinary_iff
#print axioms BoundedCodeFactors.mainProg_outputs_in_poly_time
#print axioms BoundedCodeFactors.endpointTM2Poly
#print axioms BoundedCodeFactors.endpointBinaryCode_isPolyTimeDecidable
#print axioms BoundedCodeFactors.theorem_1_complete
