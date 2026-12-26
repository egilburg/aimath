module

public import Solution

@[expose] public section

/-!
# Verification Audit — `ComplexityFMCInclusion` and `ComplexityFMCInclusionPalomar`

Checks the exact exported types (with `pp.funBinderTypes true`) and transitive
axioms of every numbered theorem, lemma, complexity foundation, and guard check
in `ComplexityFMCInclusion` (all 55 original `r6` audit declarations) plus all
19 Comparator endpoints in `ComplexityFMCInclusionPalomar`.

Every declaration uses only the permitted axioms
`propext`, `Classical.choice` and `Quot.sound`.
-/

set_option pp.funBinderTypes true

-- === Audit group 1: PDF Lemma 3 (`lem:fiber`) & Pins Orientation (`eq:pins`) ===
#check @ComplexityFMCInclusion.univariate_cyclotomic_split
#check @ComplexityFMCInclusion.square_code_split
#check @ComplexityFMCInclusion.lemma_1_fiber_marker_unique
#check @ComplexityFMCInclusion.lemma_1_fiber_marker_conv
#check @ComplexityFMCInclusion.lemma_1_fiber_marker_poly
#check @ComplexityFMCInclusion.lemma_1_fiber_nomarker_unique
#check @ComplexityFMCInclusion.lemma_1_fiber_nomarker_conv
#check @ComplexityFMCInclusion.lemma_1_fiber_nomarker_poly
#check @ComplexityFMCInclusion.pins_orientation
#print axioms ComplexityFMCInclusion.univariate_cyclotomic_split
#print axioms ComplexityFMCInclusion.square_code_split
#print axioms ComplexityFMCInclusion.lemma_1_fiber_marker_unique
#print axioms ComplexityFMCInclusion.lemma_1_fiber_marker_conv
#print axioms ComplexityFMCInclusion.lemma_1_fiber_marker_poly
#print axioms ComplexityFMCInclusion.lemma_1_fiber_nomarker_unique
#print axioms ComplexityFMCInclusion.lemma_1_fiber_nomarker_conv
#print axioms ComplexityFMCInclusion.lemma_1_fiber_nomarker_poly
#print axioms ComplexityFMCInclusion.pins_orientation

-- === Audit group 2: Order-30 Core, 1,571 Local Profiles, & Unbounded Math Core ===
#check @ComplexityFMCInclusion.order30_clause_nae
#check @ComplexityFMCInclusion.localTemplate_char
#check @ComplexityFMCInclusion.all_local_profiles_verified
#check @ComplexityFMCInclusion.Unbounded.unboundedDict_isCode
#check @ComplexityFMCInclusion.Unbounded.unboundedDict_length_le_30
#check @ComplexityFMCInclusion.Unbounded.unbounded_no_superalphabet
#check @ComplexityFMCInclusion.Unbounded.unbounded_yes_positive_completion
#check @ComplexityFMCInclusion.Unbounded.unbounded_yes_superalphabet
#print axioms ComplexityFMCInclusion.order30_clause_nae
#print axioms ComplexityFMCInclusion.localTemplate_char
#print axioms ComplexityFMCInclusion.all_local_profiles_verified
#print axioms ComplexityFMCInclusion.Unbounded.unboundedDict_isCode
#print axioms ComplexityFMCInclusion.Unbounded.unboundedDict_length_le_30
#print axioms ComplexityFMCInclusion.Unbounded.unbounded_no_superalphabet
#print axioms ComplexityFMCInclusion.Unbounded.unbounded_yes_positive_completion
#print axioms ComplexityFMCInclusion.Unbounded.unbounded_yes_superalphabet

-- === Audit group 3: Theorem 1 (`thm:unbounded`) ===
#check @ComplexityFMCInclusion.unboundedReduction_correct
#check @ComplexityFMCInclusion.theorem_1_unbounded_ordinary_hard
#check @ComplexityFMCInclusion.theorem_1_unbounded_positive_hard
#check @ComplexityFMCInclusion.theorem_1_fixed_cap_ordinary_np_complete
#check @ComplexityFMCInclusion.theorem_1_fixed_cap_positive_np_complete
#check @ComplexityFMCInclusion.theorem_1_unbounded
#print axioms ComplexityFMCInclusion.unboundedReduction_correct
#print axioms ComplexityFMCInclusion.theorem_1_unbounded_ordinary_hard
#print axioms ComplexityFMCInclusion.theorem_1_unbounded_positive_hard
#print axioms ComplexityFMCInclusion.theorem_1_fixed_cap_ordinary_np_complete
#print axioms ComplexityFMCInclusion.theorem_1_fixed_cap_positive_np_complete
#print axioms ComplexityFMCInclusion.theorem_1_unbounded

-- === Audit group 4: Binary Construction, Positive Completion, PDF Lemma 4 (`lem:lock`), & Color Recovery ===
#check @ComplexityFMCInclusion.D_bin_isCode
#check @ComplexityFMCInclusion.D_bin_max_length
#check @ComplexityFMCInclusion.D_bin_log_bound
#check @ComplexityFMCInclusion.binary_yes_positive_completion
#check @ComplexityFMCInclusion.binary_yes_positive_completion_edges
#check @ComplexityFMCInclusion.PF_deg_eq
#check @ComplexityFMCInclusion.QF_deg_eq
#check @ComplexityFMCInclusion.binary_locking
#check @ComplexityFMCInclusion.binary_no_color_recovery
#check @ComplexityFMCInclusion.binary_no_color_recovery_edges
#print axioms ComplexityFMCInclusion.D_bin_isCode
#print axioms ComplexityFMCInclusion.D_bin_max_length
#print axioms ComplexityFMCInclusion.D_bin_log_bound
#print axioms ComplexityFMCInclusion.binary_yes_positive_completion
#print axioms ComplexityFMCInclusion.binary_yes_positive_completion_edges
#print axioms ComplexityFMCInclusion.PF_deg_eq
#print axioms ComplexityFMCInclusion.QF_deg_eq
#print axioms ComplexityFMCInclusion.binary_locking
#print axioms ComplexityFMCInclusion.binary_no_color_recovery
#print axioms ComplexityFMCInclusion.binary_no_color_recovery_edges

-- === Audit group 5: Theorem 2 (`thm:binary`) ===
#check @ComplexityFMCInclusion.binaryReduction_correct
#check @ComplexityFMCInclusion.theorem_2_binary_samelen_ordinary_np_complete
#check @ComplexityFMCInclusion.theorem_2_binary_samelen_positive_np_complete
#check @ComplexityFMCInclusion.theorem_2_binary_cap_ordinary_np_complete
#check @ComplexityFMCInclusion.theorem_2_binary_cap_positive_np_complete
#check @ComplexityFMCInclusion.theorem_2_binary
#print axioms ComplexityFMCInclusion.binaryReduction_correct
#print axioms ComplexityFMCInclusion.theorem_2_binary_samelen_ordinary_np_complete
#print axioms ComplexityFMCInclusion.theorem_2_binary_samelen_positive_np_complete
#print axioms ComplexityFMCInclusion.theorem_2_binary_cap_ordinary_np_complete
#print axioms ComplexityFMCInclusion.theorem_2_binary_cap_positive_np_complete
#print axioms ComplexityFMCInclusion.theorem_2_binary

-- === Audit group 6: FinTM2 Complexity Foundation, Cook–Levin, & Source NP-Completeness ===
#check @ComplexityFMCInclusion.inP_iff_isPolyTimeDecidable
#check @ComplexityFMCInclusion.PolyManyOneReducible.trans
#check @ComplexityFMCInclusion.inNP_of_polyManyOneReducible
#check @ComplexityFMCInclusion.compileFinTM2_simulates
#check @ComplexityFMCInclusion.cook_levin_3sat
#check @ComplexityFMCInclusion.threeSAT_npHard
#check @ComplexityFMCInclusion.threeSAT_npComplete
#check @ComplexityFMCInclusion.threeSAT_to_nae3sat
#check @ComplexityFMCInclusion.nae3sat_inNP
#check @ComplexityFMCInclusion.nae3sat_npHard
#check @ComplexityFMCInclusion.nae3sat_npComplete
#check @ComplexityFMCInclusion.threeSAT_to_graph3Colorable
#check @ComplexityFMCInclusion.graph3Colorable_inNP
#check @ComplexityFMCInclusion.graph3Colorable_npHard
#check @ComplexityFMCInclusion.graph3Colorable_npComplete
#check @ComplexityFMCInclusion.duplicate_singleton_not_mem_binaryFMCInclusionSameLen
#print axioms ComplexityFMCInclusion.inP_iff_isPolyTimeDecidable
#print axioms ComplexityFMCInclusion.PolyManyOneReducible.trans
#print axioms ComplexityFMCInclusion.inNP_of_polyManyOneReducible
#print axioms ComplexityFMCInclusion.compileFinTM2_simulates
#print axioms ComplexityFMCInclusion.cook_levin_3sat
#print axioms ComplexityFMCInclusion.threeSAT_npHard
#print axioms ComplexityFMCInclusion.threeSAT_npComplete
#print axioms ComplexityFMCInclusion.threeSAT_to_nae3sat
#print axioms ComplexityFMCInclusion.nae3sat_inNP
#print axioms ComplexityFMCInclusion.nae3sat_npHard
#print axioms ComplexityFMCInclusion.nae3sat_npComplete
#print axioms ComplexityFMCInclusion.threeSAT_to_graph3Colorable
#print axioms ComplexityFMCInclusion.graph3Colorable_inNP
#print axioms ComplexityFMCInclusion.graph3Colorable_npHard
#print axioms ComplexityFMCInclusion.graph3Colorable_npComplete
#print axioms ComplexityFMCInclusion.duplicate_singleton_not_mem_binaryFMCInclusionSameLen

-- === Audit group 7: All 19 Palomar Comparator Endpoints (`ComplexityFMCInclusionPalomar`) ===
#check @ComplexityFMCInclusionPalomar.lemma_1_fiber_marker_unique
#check @ComplexityFMCInclusionPalomar.lemma_1_fiber_marker_poly
#check @ComplexityFMCInclusionPalomar.lemma_1_fiber_nomarker_unique
#check @ComplexityFMCInclusionPalomar.lemma_1_fiber_nomarker_poly
#check @ComplexityFMCInclusionPalomar.pins_orientation
#check @ComplexityFMCInclusionPalomar.theorem_1_unbounded_ordinary_hard
#check @ComplexityFMCInclusionPalomar.theorem_1_unbounded_positive_hard
#check @ComplexityFMCInclusionPalomar.theorem_1_hardness_with_input_bound
#check @ComplexityFMCInclusionPalomar.theorem_1_fixed_cap_ordinary_np_complete
#check @ComplexityFMCInclusionPalomar.theorem_1_fixed_cap_positive_np_complete
#check @ComplexityFMCInclusionPalomar.theorem_1_unbounded_reduction
#check @ComplexityFMCInclusionPalomar.lemma_2_binary_locking
#check @ComplexityFMCInclusionPalomar.theorem_2_binary_samelen_ordinary_np_complete
#check @ComplexityFMCInclusionPalomar.theorem_2_binary_samelen_positive_np_complete
#check @ComplexityFMCInclusionPalomar.theorem_2_binary_cap_ordinary_np_complete
#check @ComplexityFMCInclusionPalomar.theorem_2_binary_cap_positive_np_complete
#check @ComplexityFMCInclusionPalomar.theorem_2_binary_guards
#check @ComplexityFMCInclusionPalomar.nae3sat_npComplete
#check @ComplexityFMCInclusionPalomar.graph3Colorable_npComplete
#print axioms ComplexityFMCInclusionPalomar.lemma_1_fiber_marker_unique
#print axioms ComplexityFMCInclusionPalomar.lemma_1_fiber_marker_poly
#print axioms ComplexityFMCInclusionPalomar.lemma_1_fiber_nomarker_unique
#print axioms ComplexityFMCInclusionPalomar.lemma_1_fiber_nomarker_poly
#print axioms ComplexityFMCInclusionPalomar.pins_orientation
#print axioms ComplexityFMCInclusionPalomar.theorem_1_unbounded_ordinary_hard
#print axioms ComplexityFMCInclusionPalomar.theorem_1_unbounded_positive_hard
#print axioms ComplexityFMCInclusionPalomar.theorem_1_hardness_with_input_bound
#print axioms ComplexityFMCInclusionPalomar.theorem_1_fixed_cap_ordinary_np_complete
#print axioms ComplexityFMCInclusionPalomar.theorem_1_fixed_cap_positive_np_complete
#print axioms ComplexityFMCInclusionPalomar.theorem_1_unbounded_reduction
#print axioms ComplexityFMCInclusionPalomar.lemma_2_binary_locking
#print axioms ComplexityFMCInclusionPalomar.theorem_2_binary_samelen_ordinary_np_complete
#print axioms ComplexityFMCInclusionPalomar.theorem_2_binary_samelen_positive_np_complete
#print axioms ComplexityFMCInclusionPalomar.theorem_2_binary_cap_ordinary_np_complete
#print axioms ComplexityFMCInclusionPalomar.theorem_2_binary_cap_positive_np_complete
#print axioms ComplexityFMCInclusionPalomar.theorem_2_binary_guards
#print axioms ComplexityFMCInclusionPalomar.nae3sat_npComplete
#print axioms ComplexityFMCInclusionPalomar.graph3Colorable_npComplete
