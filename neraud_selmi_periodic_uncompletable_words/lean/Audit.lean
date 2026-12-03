import NeraudSelmiPeriodic

set_option pp.fullNames true

/-!
# Verification Audit for `NeraudSelmiPeriodic`

Comprehensive type-check (`#check`) and axiom audit (`#print axioms`) across all 6 modules
of `NeraudSelmiPeriodic` (*A counterexample to the Néraud–Selmi conjecture on periodic
uncompletable words*):
1. `NeraudSelmiPeriodic.Certificate` (`CodeDegree.Periodic`)
2. `NeraudSelmiPeriodic.Defs` (General definitions, reader, Lemma 2, Lemma 3)
3. `NeraudSelmiPeriodic.Example` (Theorem 1, Corollary 4, Appendix A shortest missing factor)
4. `NeraudSelmiPeriodic.MinHeight` (Canonical reduction, refutation trees, Theorem 5, Corollary 6)
5. `NeraudSelmiPeriodic.LinearExcess` (Section 5 and Appendix B binary lift, Theorem 7, uniform `k + C` refutation)
6. `NeraudSelmiPeriodic.SmallGapPalette` (Section 6 deciphering delay, cyclic-shift averaging, Theorem 8)
-/

-- === 1. `Certificate.lean` (`CodeDegree.Periodic`) ===
#check CodeDegree.Periodic.t
#check CodeDegree.Periodic.dictionary
#check CodeDegree.Periodic.excludedPower
#check CodeDegree.Periodic.all_powers_factor
#check CodeDegree.Periodic.t_root_uncompletable
#check CodeDegree.Periodic.dictionary_prefix_free
#check CodeDegree.Periodic.height_five
#check CodeDegree.Periodic.excluded_power_missing

#print axioms CodeDegree.Periodic.all_powers_factor
#print axioms CodeDegree.Periodic.t_root_uncompletable
#print axioms CodeDegree.Periodic.dictionary_prefix_free
#print axioms CodeDegree.Periodic.height_five
#print axioms CodeDegree.Periodic.excluded_power_missing

-- === 2. `Defs.lean` (General Definitions, Reader, Lemma 2, Lemma 3) ===
#check NeraudSelmiPeriodic.Pref
#check NeraudSelmiPeriodic.Fact
#check NeraudSelmiPeriodic.Uncompletable
#check NeraudSelmiPeriodic.HasMaxHeight
#check NeraudSelmiPeriodic.Height
#check NeraudSelmiPeriodic.streamLetter
#check NeraudSelmiPeriodic.streamBlock
#check NeraudSelmiPeriodic.BoundaryEdge
#check NeraudSelmiPeriodic.BoundaryWalk
#check NeraudSelmiPeriodic.HasBoundaryCycle
#check NeraudSelmiPeriodic.ProperPrefixes
#check NeraudSelmiPeriodic.readerStep
#check NeraudSelmiPeriodic.readerRun
#check NeraudSelmiPeriodic.height_le_iff
#check NeraudSelmiPeriodic.streamBlock_wordPower
#check NeraudSelmiPeriodic.boundaryWalk_sound
#check NeraudSelmiPeriodic.readerRun_wordMonoid
#check NeraudSelmiPeriodic.mem_pref_wordMonoid_iff_readerRun
#check NeraudSelmiPeriodic.mem_fact_wordMonoid_iff_readerRun
#check NeraudSelmiPeriodic.lemma_2_boundary_cycle_iff
#check NeraudSelmiPeriodic.lemma_3_prefix_cycle_iff_pow

#print axioms NeraudSelmiPeriodic.height_le_iff
#print axioms NeraudSelmiPeriodic.streamBlock_wordPower
#print axioms NeraudSelmiPeriodic.boundaryWalk_sound
#print axioms NeraudSelmiPeriodic.readerRun_wordMonoid
#print axioms NeraudSelmiPeriodic.mem_pref_wordMonoid_iff_readerRun
#print axioms NeraudSelmiPeriodic.mem_fact_wordMonoid_iff_readerRun
#print axioms NeraudSelmiPeriodic.lemma_2_boundary_cycle_iff
#print axioms NeraudSelmiPeriodic.lemma_3_prefix_cycle_iff_pow

-- === 3. `Example.lean` (Theorem 1, Corollary 4, Appendix A) ===
#check NeraudSelmiPeriodic.exDict
#check NeraudSelmiPeriodic.exT
#check NeraudSelmiPeriodic.exSep6
#check NeraudSelmiPeriodic.w20
#check NeraudSelmiPeriodic.mem_exDict_iff
#check NeraudSelmiPeriodic.mem_wordMonoid_exDict_iff
#check NeraudSelmiPeriodic.mem_fact_exDict_iff
#check NeraudSelmiPeriodic.exDict_nonempty
#check NeraudSelmiPeriodic.exDict_isPrefixCode
#check NeraudSelmiPeriodic.exDict_hasMaxHeight_five
#check NeraudSelmiPeriodic.exDict_height_eq_five
#check NeraudSelmiPeriodic.exT_length
#check NeraudSelmiPeriodic.exT_not_mem_pref
#check NeraudSelmiPeriodic.exT_unique_length_five_outside_pref
#check NeraudSelmiPeriodic.exSep6_length
#check NeraudSelmiPeriodic.ex_all_powers_factor
#check NeraudSelmiPeriodic.ex_sep6_pow5_not_mem_fact
#check NeraudSelmiPeriodic.theorem_1_complete
#check NeraudSelmiPeriodic.exT_unbordered
#check NeraudSelmiPeriodic.exDict_boundaryCycle_of_no_exT
#check NeraudSelmiPeriodic.corollary_4_shortest_excluded_period
#check NeraudSelmiPeriodic.shortest_missing_factor_eq_20

#print axioms NeraudSelmiPeriodic.mem_exDict_iff
#print axioms NeraudSelmiPeriodic.mem_wordMonoid_exDict_iff
#print axioms NeraudSelmiPeriodic.mem_fact_exDict_iff
#print axioms NeraudSelmiPeriodic.exDict_nonempty
#print axioms NeraudSelmiPeriodic.exDict_isPrefixCode
#print axioms NeraudSelmiPeriodic.exDict_hasMaxHeight_five
#print axioms NeraudSelmiPeriodic.exDict_height_eq_five
#print axioms NeraudSelmiPeriodic.exT_length
#print axioms NeraudSelmiPeriodic.exT_not_mem_pref
#print axioms NeraudSelmiPeriodic.exT_unique_length_five_outside_pref
#print axioms NeraudSelmiPeriodic.exSep6_length
#print axioms NeraudSelmiPeriodic.ex_all_powers_factor
#print axioms NeraudSelmiPeriodic.ex_sep6_pow5_not_mem_fact
#print axioms NeraudSelmiPeriodic.theorem_1_complete
#print axioms NeraudSelmiPeriodic.exT_unbordered
#print axioms NeraudSelmiPeriodic.exDict_boundaryCycle_of_no_exT
#print axioms NeraudSelmiPeriodic.corollary_4_shortest_excluded_period
#print axioms NeraudSelmiPeriodic.shortest_missing_factor_eq_20

-- === 4. `MinHeight.lean` (Canonical Reduction, Refutation Trees, Theorem 5, Corollary 6) ===
#check NeraudSelmiPeriodic.firstOccurrences
#check NeraudSelmiPeriodic.isCanonical
#check NeraudSelmiPeriodic.wordsFin4
#check NeraudSelmiPeriodic.canonicalPatterns
#check NeraudSelmiPeriodic.canonicalizeWord
#check NeraudSelmiPeriodic.canonicalPatterns_count
#check NeraudSelmiPeriodic.Trie4
#check NeraudSelmiPeriodic.RefuteTree
#check NeraudSelmiPeriodic.checkRefuteTree
#check NeraudSelmiPeriodic.trie4_notPref_sound
#check NeraudSelmiPeriodic.trie4_insertPF_sound
#check NeraudSelmiPeriodic.checkRefuteTree_sound
#check NeraudSelmiPeriodic.refutationTrees
#check NeraudSelmiPeriodic.refutationTrees_verified
#check NeraudSelmiPeriodic.reduction_to_canonical_pattern
#check NeraudSelmiPeriodic.theorem_5_min_height_delay_zero
#check NeraudSelmiPeriodic.corollary_6_min_height_five_arbitrary_alphabet

#print axioms NeraudSelmiPeriodic.canonicalPatterns_count
#print axioms NeraudSelmiPeriodic.trie4_notPref_sound
#print axioms NeraudSelmiPeriodic.trie4_insertPF_sound
#print axioms NeraudSelmiPeriodic.checkRefuteTree_sound
#print axioms NeraudSelmiPeriodic.refutationTrees_verified
#print axioms NeraudSelmiPeriodic.reduction_to_canonical_pattern
#print axioms NeraudSelmiPeriodic.theorem_5_min_height_delay_zero
#print axioms NeraudSelmiPeriodic.corollary_6_min_height_five_arbitrary_alphabet

-- === 5. `LinearExcess.lean` (Section 5 & Appendix B Binary Lift, Theorem 7) ===
#check NeraudSelmiPeriodic.sigma
#check NeraudSelmiPeriodic.exists_pow_not_mem_fact_iff_pow_height_not_mem_fact
#check NeraudSelmiPeriodic.sigma_eq_sInf_height_pow
#check NeraudSelmiPeriodic.sigma_le_of_witness
#check NeraudSelmiPeriodic.le_sigma_of_forall_lt
#check NeraudSelmiPeriodic.sigma_eq_of_bounds
#check NeraudSelmiPeriodic.exists_pow_not_mem_fact_of_incomplete
#check NeraudSelmiPeriodic.seedHole
#check NeraudSelmiPeriodic.seedE
#check NeraudSelmiPeriodic.seedDictList
#check NeraudSelmiPeriodic.seedDict
#check NeraudSelmiPeriodic.mem_seedDict_iff
#check NeraudSelmiPeriodic.seedDict_nonempty
#check NeraudSelmiPeriodic.seedDict_len_six_or_eight
#check NeraudSelmiPeriodic.seedDict_hasMaxHeight
#check NeraudSelmiPeriodic.seedDict_height_eq
#check NeraudSelmiPeriodic.seedDict_isPrefixCode
#check NeraudSelmiPeriodic.seedHole_length
#check NeraudSelmiPeriodic.seedHole_unbordered
#check NeraudSelmiPeriodic.seedHole_not_mem_pref
#check NeraudSelmiPeriodic.seedDict_window_edge
#check NeraudSelmiPeriodic.seedDict_boundaryCycle_of_no_seedHole
#check NeraudSelmiPeriodic.encodeLSB
#check NeraudSelmiPeriodic.seedDict_short_gaps_cycle
#check NeraudSelmiPeriodic.seedDict_all_short_periods_cycle
#check NeraudSelmiPeriodic.seedTailPairs
#check NeraudSelmiPeriodic.seedTailPairs_acyclic
#check NeraudSelmiPeriodic.computedTail
#check NeraudSelmiPeriodic.computedTail_mem_seedTailPairs
#check NeraudSelmiPeriodic.wordsLen
#check NeraudSelmiPeriodic.mem_wordsLen_iff
#check NeraudSelmiPeriodic.liftL
#check NeraudSelmiPeriodic.liftJ
#check NeraudSelmiPeriodic.liftDelta
#check NeraudSelmiPeriodic.liftM
#check NeraudSelmiPeriodic.lift_params_spec
#check NeraudSelmiPeriodic.first11Offset
#check NeraudSelmiPeriodic.yTargetLen
#check NeraudSelmiPeriodic.yCode
#check NeraudSelmiPeriodic.yProj
#check NeraudSelmiPeriodic.yBlockB
#check NeraudSelmiPeriodic.yBlockC
#check NeraudSelmiPeriodic.yListsOfLen
#check NeraudSelmiPeriodic.mem_yListsOfLen_iff
#check NeraudSelmiPeriodic.liftCode0
#check NeraudSelmiPeriodic.liftRoot0
#check NeraudSelmiPeriodic.liftCode
#check NeraudSelmiPeriodic.liftRoot
#check NeraudSelmiPeriodic.uniqueRootCode
#check NeraudSelmiPeriodic.yTargetLen_bounds
#check NeraudSelmiPeriodic.yTargetLen_depends_take
#check NeraudSelmiPeriodic.mem_yCode_iff
#check NeraudSelmiPeriodic.yCode_isPrefixCode
#check NeraudSelmiPeriodic.yBlockB_length
#check NeraudSelmiPeriodic.yBlockC_length
#check NeraudSelmiPeriodic.yBlockB_mem_yCode
#check NeraudSelmiPeriodic.yBlockC_mem_yCode
#check NeraudSelmiPeriodic.yProj_yBlockB
#check NeraudSelmiPeriodic.yProj_yBlockC
#check NeraudSelmiPeriodic.yCode_nonempty
#check NeraudSelmiPeriodic.mem_liftCode0_iff
#check NeraudSelmiPeriodic.liftCode0_nonempty
#check NeraudSelmiPeriodic.liftCode0_isPrefixCode
#check NeraudSelmiPeriodic.liftCode0_height
#check NeraudSelmiPeriodic.liftRoot0_length
#check NeraudSelmiPeriodic.liftRoot0_not_mem_pref
#check NeraudSelmiPeriodic.liftCode_nonempty
#check NeraudSelmiPeriodic.liftCode_isPrefixCode
#check NeraudSelmiPeriodic.liftCode_height
#check NeraudSelmiPeriodic.liftRoot_length
#check NeraudSelmiPeriodic.liftRoot_not_mem_pref
#check NeraudSelmiPeriodic.yParseStepLen
#check NeraudSelmiPeriodic.yParsePos
#check NeraudSelmiPeriodic.yParseTok
#check NeraudSelmiPeriodic.yParseTok_mem_yCode
#check NeraudSelmiPeriodic.yParse_cross_liftRoot0_alignment
#check NeraudSelmiPeriodic.liftCode0_short_gaps_cycle
#check NeraudSelmiPeriodic.liftCode_short_gaps_fact
#check NeraudSelmiPeriodic.seedPrefixForTail
#check NeraudSelmiPeriodic.seedPrefixForTail_spec
#check NeraudSelmiPeriodic.exactGap
#check NeraudSelmiPeriodic.exactGap_concat
#check NeraudSelmiPeriodic.no_extended_root_in_exact_stream
#check NeraudSelmiPeriodic.liftCode_exact_gap_missing
#check NeraudSelmiPeriodic.uniqueRootCode_nonempty
#check NeraudSelmiPeriodic.uniqueRootCode_isPrefixCode
#check NeraudSelmiPeriodic.uniqueRootCode_height
#check NeraudSelmiPeriodic.uniqueRootCode_root_not_mem_pref
#check NeraudSelmiPeriodic.uniqueRootCode_root_unique
#check NeraudSelmiPeriodic.uniqueRootCode_incomplete
#check NeraudSelmiPeriodic.theorem_7_lift
#check NeraudSelmiPeriodic.theorem_7_refutes_uniform_additive_bound
#check NeraudSelmiPeriodic.lift_witness_length_lower_bound

#print axioms NeraudSelmiPeriodic.sigma
#print axioms NeraudSelmiPeriodic.exists_pow_not_mem_fact_iff_pow_height_not_mem_fact
#print axioms NeraudSelmiPeriodic.sigma_eq_sInf_height_pow
#print axioms NeraudSelmiPeriodic.sigma_le_of_witness
#print axioms NeraudSelmiPeriodic.le_sigma_of_forall_lt
#print axioms NeraudSelmiPeriodic.sigma_eq_of_bounds
#print axioms NeraudSelmiPeriodic.exists_pow_not_mem_fact_of_incomplete
#print axioms NeraudSelmiPeriodic.mem_seedDict_iff
#print axioms NeraudSelmiPeriodic.seedDict_nonempty
#print axioms NeraudSelmiPeriodic.seedDict_len_six_or_eight
#print axioms NeraudSelmiPeriodic.seedDict_hasMaxHeight
#print axioms NeraudSelmiPeriodic.seedDict_height_eq
#print axioms NeraudSelmiPeriodic.seedDict_isPrefixCode
#print axioms NeraudSelmiPeriodic.seedHole_length
#print axioms NeraudSelmiPeriodic.seedHole_unbordered
#print axioms NeraudSelmiPeriodic.seedHole_not_mem_pref
#print axioms NeraudSelmiPeriodic.seedDict_window_edge
#print axioms NeraudSelmiPeriodic.seedDict_boundaryCycle_of_no_seedHole
#print axioms NeraudSelmiPeriodic.seedDict_short_gaps_cycle
#print axioms NeraudSelmiPeriodic.seedDict_all_short_periods_cycle
#print axioms NeraudSelmiPeriodic.seedTailPairs_acyclic
#print axioms NeraudSelmiPeriodic.computedTail_mem_seedTailPairs
#print axioms NeraudSelmiPeriodic.mem_wordsLen_iff
#print axioms NeraudSelmiPeriodic.lift_params_spec
#print axioms NeraudSelmiPeriodic.mem_yListsOfLen_iff
#print axioms NeraudSelmiPeriodic.yTargetLen_bounds
#print axioms NeraudSelmiPeriodic.yTargetLen_depends_take
#print axioms NeraudSelmiPeriodic.mem_yCode_iff
#print axioms NeraudSelmiPeriodic.yCode_isPrefixCode
#print axioms NeraudSelmiPeriodic.yBlockB_length
#print axioms NeraudSelmiPeriodic.yBlockC_length
#print axioms NeraudSelmiPeriodic.yBlockB_mem_yCode
#print axioms NeraudSelmiPeriodic.yBlockC_mem_yCode
#print axioms NeraudSelmiPeriodic.yProj_yBlockB
#print axioms NeraudSelmiPeriodic.yProj_yBlockC
#print axioms NeraudSelmiPeriodic.yCode_nonempty
#print axioms NeraudSelmiPeriodic.mem_liftCode0_iff
#print axioms NeraudSelmiPeriodic.liftCode0_nonempty
#print axioms NeraudSelmiPeriodic.liftCode0_isPrefixCode
#print axioms NeraudSelmiPeriodic.liftCode0_height
#print axioms NeraudSelmiPeriodic.liftRoot0_length
#print axioms NeraudSelmiPeriodic.liftRoot0_not_mem_pref
#print axioms NeraudSelmiPeriodic.liftCode_nonempty
#print axioms NeraudSelmiPeriodic.liftCode_isPrefixCode
#print axioms NeraudSelmiPeriodic.liftCode_height
#print axioms NeraudSelmiPeriodic.liftRoot_length
#print axioms NeraudSelmiPeriodic.liftRoot_not_mem_pref
#print axioms NeraudSelmiPeriodic.yParseTok_mem_yCode
#print axioms NeraudSelmiPeriodic.yParse_cross_liftRoot0_alignment
#print axioms NeraudSelmiPeriodic.liftCode0_short_gaps_cycle
#print axioms NeraudSelmiPeriodic.liftCode_short_gaps_fact
#print axioms NeraudSelmiPeriodic.seedPrefixForTail_spec
#print axioms NeraudSelmiPeriodic.exactGap_concat
#print axioms NeraudSelmiPeriodic.no_extended_root_in_exact_stream
#print axioms NeraudSelmiPeriodic.liftCode_exact_gap_missing
#print axioms NeraudSelmiPeriodic.uniqueRootCode_nonempty
#print axioms NeraudSelmiPeriodic.uniqueRootCode_isPrefixCode
#print axioms NeraudSelmiPeriodic.uniqueRootCode_height
#print axioms NeraudSelmiPeriodic.uniqueRootCode_root_not_mem_pref
#print axioms NeraudSelmiPeriodic.uniqueRootCode_root_unique
#print axioms NeraudSelmiPeriodic.uniqueRootCode_incomplete
#print axioms NeraudSelmiPeriodic.theorem_7_lift
#print axioms NeraudSelmiPeriodic.theorem_7_refutes_uniform_additive_bound
#print axioms NeraudSelmiPeriodic.lift_witness_length_lower_bound

-- === 6. `SmallGapPalette.lean` (Section 6 Small Gap Palette, Theorem 8) ===
#check NeraudSelmiPeriodic.wordPowLang
#check NeraudSelmiPeriodic.HasDecipheringDelay
#check NeraudSelmiPeriodic.HasFiniteDecipheringDelay
#check NeraudSelmiPeriodic.leastDecipheringDelay
#check NeraudSelmiPeriodic.IsRightUncompletable
#check NeraudSelmiPeriodic.interleaveSep
#check NeraudSelmiPeriodic.hasDecipheringDelay_zero_iff_isPrefixCode
#check NeraudSelmiPeriodic.hasDecipheringDelay_mono
#check NeraudSelmiPeriodic.hasDecipheringDelay_isCode
#check NeraudSelmiPeriodic.leastDecipheringDelay_spec
#check NeraudSelmiPeriodic.missing_pure_power_of_no_pure_codeword
#check NeraudSelmiPeriodic.exists_unique_pure_codeword
#check NeraudSelmiPeriodic.PureTransition
#check NeraudSelmiPeriodic.pureCut_on_cycle
#check NeraudSelmiPeriodic.pureTransition_unique_target
#check NeraudSelmiPeriodic.pureWordFunc
#check NeraudSelmiPeriodic.pureWordFunc_eq_some_iff
#check NeraudSelmiPeriodic.pureWordFunc_hole_of_add_b_dvd
#check NeraudSelmiPeriodic.pureTransition_replicate_a_iff
#check NeraudSelmiPeriodic.pureTransition_append_shift
#check NeraudSelmiPeriodic.applyShift
#check NeraudSelmiPeriodic.applyShifts
#check NeraudSelmiPeriodic.cyclic_shift_averaging
#check NeraudSelmiPeriodic.exists_shift_palette_log
#check NeraudSelmiPeriodic.pureWordFunc_injective_of_rev_delay
#check NeraudSelmiPeriodic.exists_shift_palette_injective
#check NeraudSelmiPeriodic.missing_interleaveSep_of_killing_shifts
#check NeraudSelmiPeriodic.theorem_8_small_gap_palette_general
#check NeraudSelmiPeriodic.theorem_8_small_gap_palette_bidirectional
#check NeraudSelmiPeriodic.theorem_8_small_gap_palette
#check NeraudSelmiPeriodic.theorem_8_small_gap_palette_least_delay

#print axioms NeraudSelmiPeriodic.wordPowLang
#print axioms NeraudSelmiPeriodic.HasDecipheringDelay
#print axioms NeraudSelmiPeriodic.HasFiniteDecipheringDelay
#print axioms NeraudSelmiPeriodic.leastDecipheringDelay
#print axioms NeraudSelmiPeriodic.IsRightUncompletable
#print axioms NeraudSelmiPeriodic.interleaveSep
#print axioms NeraudSelmiPeriodic.hasDecipheringDelay_zero_iff_isPrefixCode
#print axioms NeraudSelmiPeriodic.hasDecipheringDelay_mono
#print axioms NeraudSelmiPeriodic.hasDecipheringDelay_isCode
#print axioms NeraudSelmiPeriodic.leastDecipheringDelay_spec
#print axioms NeraudSelmiPeriodic.missing_pure_power_of_no_pure_codeword
#print axioms NeraudSelmiPeriodic.exists_unique_pure_codeword
#print axioms NeraudSelmiPeriodic.PureTransition
#print axioms NeraudSelmiPeriodic.pureCut_on_cycle
#print axioms NeraudSelmiPeriodic.pureTransition_unique_target
#print axioms NeraudSelmiPeriodic.pureWordFunc
#print axioms NeraudSelmiPeriodic.pureWordFunc_eq_some_iff
#print axioms NeraudSelmiPeriodic.pureWordFunc_hole_of_add_b_dvd
#print axioms NeraudSelmiPeriodic.pureTransition_replicate_a_iff
#print axioms NeraudSelmiPeriodic.pureTransition_append_shift
#print axioms NeraudSelmiPeriodic.cyclic_shift_averaging
#print axioms NeraudSelmiPeriodic.exists_shift_palette_log
#print axioms NeraudSelmiPeriodic.pureWordFunc_injective_of_rev_delay
#print axioms NeraudSelmiPeriodic.exists_shift_palette_injective
#print axioms NeraudSelmiPeriodic.missing_interleaveSep_of_killing_shifts
#print axioms NeraudSelmiPeriodic.theorem_8_small_gap_palette_general
#print axioms NeraudSelmiPeriodic.theorem_8_small_gap_palette_bidirectional
#print axioms NeraudSelmiPeriodic.theorem_8_small_gap_palette
#print axioms NeraudSelmiPeriodic.theorem_8_small_gap_palette_least_delay

-- The exact onset of the construction in Appendix B.
#check NeraudSelmiPeriodic.liftRoot_87_prefix_readable
#check NeraudSelmiPeriodic.liftConstruction_cutoff
#print axioms NeraudSelmiPeriodic.liftRoot_87_prefix_readable
#print axioms NeraudSelmiPeriodic.liftConstruction_cutoff
