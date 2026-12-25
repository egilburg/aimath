module

public import Solution

@[expose] public section

/-!
# Full Verification Audit for `PeriodicShiftCodes`

Typechecks and inspects transitive axiom footprints for all original r3 library
declarations and all 10 `PeriodicShiftCodesPalomar` Comparator endpoints.
-/

-- Defs (Orbit / Factor Characterization)
#print axioms PeriodicShiftCodes.mem_shiftFact_periodicOrbit_iff_factor_wordPower

#check @PeriodicShiftCodes.mem_shiftFact_periodicOrbit_iff_factor_wordPower

-- Section 3 / Overlap & Lemma 3
#print axioms PeriodicShiftCodes.Unbordered.primitive
#print axioms PeriodicShiftCodes.Unbordered.rotate_inj
#print axioms PeriodicShiftCodes.Primitive.rotate_inj
#print axioms PeriodicShiftCodes.wordPower_overlap_mod
#print axioms PeriodicShiftCodes.isCode_insert_wordPower_of_unbordered

#check @PeriodicShiftCodes.Unbordered.primitive
#check @PeriodicShiftCodes.Unbordered.rotate_inj
#check @PeriodicShiftCodes.Primitive.rotate_inj
#check @PeriodicShiftCodes.wordPower_overlap_mod
#check @PeriodicShiftCodes.isCode_insert_wordPower_of_unbordered

-- Section 4 / Lyndon & Least Period
#print axioms PeriodicShiftCodes.exists_leastPeriod
#print axioms PeriodicShiftCodes.IsLeastPeriod.primitive_seqBlock
#print axioms PeriodicShiftCodes.IsLyndon.unbordered
#print axioms PeriodicShiftCodes.exists_isLyndon_rotate_of_primitive
#print axioms PeriodicShiftCodes.exists_unbordered_least_period_word

#check @PeriodicShiftCodes.exists_leastPeriod
#check @PeriodicShiftCodes.IsLeastPeriod.primitive_seqBlock
#check @PeriodicShiftCodes.IsLyndon.unbordered
#check @PeriodicShiftCodes.exists_isLyndon_rotate_of_primitive
#check @PeriodicShiftCodes.exists_unbordered_least_period_word

-- Section 4 & 5 / Completion (Theorem 1 & Corollary 4)
#print axioms PeriodicShiftCodes.completeIn_insert_wordPower_of_periodWord
#print axioms PeriodicShiftCodes.theorem_1_periodic_completion
#print axioms PeriodicShiftCodes.theorem_1_periodic_completion_explicit
#print axioms PeriodicShiftCodes.theorem_1_periodic_completion_finite
#print axioms PeriodicShiftCodes.exists_single_orbit_extension
#print axioms PeriodicShiftCodes.corollary_4_finite_union_completion
#print axioms PeriodicShiftCodes.corollary_4_finite_union_completion_ncard

#check @PeriodicShiftCodes.completeIn_insert_wordPower_of_periodWord
#check @PeriodicShiftCodes.theorem_1_periodic_completion
#check @PeriodicShiftCodes.theorem_1_periodic_completion_explicit
#check @PeriodicShiftCodes.theorem_1_periodic_completion_finite
#check @PeriodicShiftCodes.exists_single_orbit_extension
#check @PeriodicShiftCodes.corollary_4_finite_union_completion
#check @PeriodicShiftCodes.corollary_4_finite_union_completion_ncard

-- Section 5 / Length Bound
#print axioms PeriodicShiftCodes.leastPeriod_ge_two_of_incomplete
#print axioms PeriodicShiftCodes.phaseGraph_acyclic
#print axioms PeriodicShiftCodes.factor_wordMonoid_length_le
#print axioms PeriodicShiftCodes.theorem_length_bound_completion

#check @PeriodicShiftCodes.leastPeriod_ge_two_of_incomplete
#check @PeriodicShiftCodes.phaseGraph_acyclic
#check @PeriodicShiftCodes.factor_wordMonoid_length_le
#check @PeriodicShiftCodes.theorem_length_bound_completion

-- Examples (Example 2 & Section 3 Bordered Counterexample)
#print axioms PeriodicShiftCodes.altSeq_hasSeqPeriod
#print axioms PeriodicShiftCodes.ex2Code_subset
#print axioms PeriodicShiftCodes.example2_isCode
#print axioms PeriodicShiftCodes.example2_unbordered_in_aba
#print axioms PeriodicShiftCodes.example2_abab_not_mem_fact
#print axioms PeriodicShiftCodes.example2_not_complete
#print axioms PeriodicShiftCodes.example2_insert_abab_isCode
#print axioms PeriodicShiftCodes.example2_insert_abab_complete
#print axioms PeriodicShiftCodes.p5Seq_hasSeqPeriod
#print axioms PeriodicShiftCodes.ex3Code_subset
#print axioms PeriodicShiftCodes.counterexample_isCode
#print axioms PeriodicShiftCodes.counterexample_ababa_not_mem_fact
#print axioms PeriodicShiftCodes.counterexample_insert_ababa_not_isCode

#check @PeriodicShiftCodes.altSeq_hasSeqPeriod
#check @PeriodicShiftCodes.ex2Code_subset
#check @PeriodicShiftCodes.example2_isCode
#check @PeriodicShiftCodes.example2_unbordered_in_aba
#check @PeriodicShiftCodes.example2_abab_not_mem_fact
#check @PeriodicShiftCodes.example2_not_complete
#check @PeriodicShiftCodes.example2_insert_abab_isCode
#check @PeriodicShiftCodes.example2_insert_abab_complete
#check @PeriodicShiftCodes.p5Seq_hasSeqPeriod
#check @PeriodicShiftCodes.ex3Code_subset
#check @PeriodicShiftCodes.counterexample_isCode
#check @PeriodicShiftCodes.counterexample_ababa_not_mem_fact
#check @PeriodicShiftCodes.counterexample_insert_ababa_not_isCode

-- Palomar Comparator Endpoints (Solution.lean)
#print axioms PeriodicShiftCodesPalomar.theorem_1_periodic_completion
#print axioms PeriodicShiftCodesPalomar.theorem_1_periodic_completion_explicit
#print axioms PeriodicShiftCodesPalomar.theorem_1_periodic_completion_finite
#print axioms PeriodicShiftCodesPalomar.example_2_alternating_orbit
#print axioms PeriodicShiftCodesPalomar.section_3_overlap_rigidity
#print axioms PeriodicShiftCodesPalomar.lemma_3_insert_unbordered_power
#print axioms PeriodicShiftCodesPalomar.section_3_bordered_counterexample
#print axioms PeriodicShiftCodesPalomar.section_5_factor_length_bound
#print axioms PeriodicShiftCodesPalomar.section_5_length_bound_completion
#print axioms PeriodicShiftCodesPalomar.corollary_4_finite_union_completion

#check @PeriodicShiftCodesPalomar.theorem_1_periodic_completion
#check @PeriodicShiftCodesPalomar.theorem_1_periodic_completion_explicit
#check @PeriodicShiftCodesPalomar.theorem_1_periodic_completion_finite
#check @PeriodicShiftCodesPalomar.example_2_alternating_orbit
#check @PeriodicShiftCodesPalomar.section_3_overlap_rigidity
#check @PeriodicShiftCodesPalomar.lemma_3_insert_unbordered_power
#check @PeriodicShiftCodesPalomar.section_3_bordered_counterexample
#check @PeriodicShiftCodesPalomar.section_5_factor_length_bound
#check @PeriodicShiftCodesPalomar.section_5_length_bound_completion
#check @PeriodicShiftCodesPalomar.corollary_4_finite_union_completion
