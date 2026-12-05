import SharpCubicCodeCompletion

/-!
# Verification Audit for `SharpCubicCodeCompletion`

Comprehensive statement-signature (`#check`) and transitive-axiom (`#print axioms`) audit
across every numbered theorem, lemma, proposition, complexity transition result, sharpness
construction, and replay control in *Sharp order bounds and a complexity transition for
finite maximal code completion* (`sharp_cubic_code_completion`, revision r2).
-/

-- === 1. `CoreDefs.lean` ===
#check SharpCubicCodeCompletion.char_completion_of_factorization
#check SharpCubicCodeCompletion.isMaximalCode_reverse_general
#check SharpCubicCodeCompletion.subsingleton_alpha_cap_iff
#check SharpCubicCodeCompletion.verifyCapWitness_sound
#check SharpCubicCodeCompletion.verifyCapWitnessAB_sound

#print axioms SharpCubicCodeCompletion.char_completion_of_factorization
#print axioms SharpCubicCodeCompletion.isMaximalCode_reverse_general
#print axioms SharpCubicCodeCompletion.subsingleton_alpha_cap_iff
#print axioms SharpCubicCodeCompletion.verifyCapWitness_sound
#print axioms SharpCubicCodeCompletion.verifyCapWitnessAB_sound

-- === 2. `IntervalFactorization.lean` ===
#check SharpCubicCodeCompletion.isIntervalFact_iff_mixedRadix
#check SharpCubicCodeCompletion.mem_allIntervalFacts_iff
#check SharpCubicCodeCompletion.allIntervalFacts_length_le
#check SharpCubicCodeCompletion.liftedComplement_iff_rowPoly
#check SharpCubicCodeCompletion.liftedComplement_mod_of_block
#check SharpCubicCodeCompletion.extendComplement_sound
#check SharpCubicCodeCompletion.extendComplement_iff
#check SharpCubicCodeCompletion.intervalFact_dyadic_Q0

#print axioms SharpCubicCodeCompletion.isIntervalFact_iff_mixedRadix
#print axioms SharpCubicCodeCompletion.mem_allIntervalFacts_iff
#print axioms SharpCubicCodeCompletion.allIntervalFacts_length_le
#print axioms SharpCubicCodeCompletion.liftedComplement_iff_rowPoly
#print axioms SharpCubicCodeCompletion.liftedComplement_mod_of_block
#print axioms SharpCubicCodeCompletion.extendComplement_sound
#print axioms SharpCubicCodeCompletion.extendComplement_iff
#print axioms SharpCubicCodeCompletion.intervalFact_dyadic_Q0

-- === 3. `CubicStructure.lean` (`lem:structure`, `eq:gap`) ===
#check SharpCubicCodeCompletion.binary_cap3_balanced_nonneg
#check SharpCubicCodeCompletion.binary_cap3_nonneg
#check SharpCubicCodeCompletion.coeff_in_zero_one_of_nonneg
#check SharpCubicCodeCompletion.lem_structure
#check SharpCubicCodeCompletion.eq_gap_layers

#print axioms SharpCubicCodeCompletion.binary_cap3_balanced_nonneg
#print axioms SharpCubicCodeCompletion.binary_cap3_nonneg
#print axioms SharpCubicCodeCompletion.coeff_in_zero_one_of_nonneg
#print axioms SharpCubicCodeCompletion.lem_structure
#print axioms SharpCubicCodeCompletion.eq_gap_layers

-- === 4. `UnarySolver.lean` (`lem:unary-row`, `eq:unary`) ===
#check SharpCubicCodeCompletion.solveUnaryRow_sound
#check SharpCubicCodeCompletion.lem_unary_row
#check SharpCubicCodeCompletion.solveCap2_sound
#check SharpCubicCodeCompletion.solveCap2_complete_of_order_le

#print axioms SharpCubicCodeCompletion.solveUnaryRow_sound
#print axioms SharpCubicCodeCompletion.lem_unary_row
#print axioms SharpCubicCodeCompletion.solveCap2_sound
#print axioms SharpCubicCodeCompletion.solveCap2_complete_of_order_le

-- === 5. `BalancedCharts.lean` (`lem:chart`, `eq:chart`, `eq:oneout`, worked example) ===
#check SharpCubicCodeCompletion.BalancedChart.toCubicCompletion
#check SharpCubicCodeCompletion.lem_chart
#check SharpCubicCodeCompletion.worked_chart_aabb_aabbb_bb
#check SharpCubicCodeCompletion.worked_chart_no_unary_cap3

#print axioms SharpCubicCodeCompletion.BalancedChart.toCubicCompletion
#print axioms SharpCubicCodeCompletion.lem_chart
#print axioms SharpCubicCodeCompletion.worked_chart_aabb_aabbb_bb
#print axioms SharpCubicCodeCompletion.worked_chart_no_unary_cap3

-- === 6. `RunsCutoff.lean` (`prop:runs`) ===
#check SharpCubicCodeCompletion.prop_runs_unary
#check SharpCubicCodeCompletion.prop_runs
#check SharpCubicCodeCompletion.prop_runs_card_bound

#print axioms SharpCubicCodeCompletion.prop_runs_unary
#print axioms SharpCubicCodeCompletion.prop_runs
#print axioms SharpCubicCodeCompletion.prop_runs_card_bound

-- === 7. `TransportOrder.lean` (`thm:order`, sharpness) ===
#check SharpCubicCodeCompletion.thm_order
#check SharpCubicCodeCompletion.thm_order_cap2
#check SharpCubicCodeCompletion.solveCap2_iff_hasCapCompletion
#check SharpCubicCodeCompletion.sharp_cap2_multiword_order_2H

#print axioms SharpCubicCodeCompletion.thm_order
#print axioms SharpCubicCodeCompletion.thm_order_cap2
#print axioms SharpCubicCodeCompletion.solveCap2_iff_hasCapCompletion
#print axioms SharpCubicCodeCompletion.sharp_cap2_multiword_order_2H

-- === 7b. `Cap3Decidability.lean` (`thm:order` decidability & finite reconstruction) ===
#check SharpCubicCodeCompletion.isCodeBool_iff
#check SharpCubicCodeCompletion.solveCap3Alpha_sound
#check SharpCubicCodeCompletion.solveCap3Alpha_isSome_iff
#check SharpCubicCodeCompletion.thm_order_decidable_reconstruct_alpha
#check SharpCubicCodeCompletion.solveCap3_sound
#check SharpCubicCodeCompletion.solveCap3_isSome_iff
#check SharpCubicCodeCompletion.decidable_hasCapCompletion3
#check SharpCubicCodeCompletion.thm_order_decidable_reconstruct

#print axioms SharpCubicCodeCompletion.isCodeBool_iff
#print axioms SharpCubicCodeCompletion.solveCap3Alpha_sound
#print axioms SharpCubicCodeCompletion.solveCap3Alpha_isSome_iff
#print axioms SharpCubicCodeCompletion.thm_order_decidable_reconstruct_alpha
#print axioms SharpCubicCodeCompletion.solveCap3_sound
#print axioms SharpCubicCodeCompletion.solveCap3_isSome_iff
#print axioms SharpCubicCodeCompletion.decidable_hasCapCompletion3
#print axioms SharpCubicCodeCompletion.thm_order_decidable_reconstruct

-- === 8. `Singletons.lean` (`thm:single`, sharpness for `H ≥ 1`, replay controls) ===
#check SharpCubicCodeCompletion.thm_single_nonexceptional
#check SharpCubicCodeCompletion.thm_single_exceptional_eq_impossible
#check SharpCubicCodeCompletion.thm_single_exceptional_eq_cap4
#check SharpCubicCodeCompletion.thm_single_exceptional_ne_bounds
#check SharpCubicCodeCompletion.thm_single_sharp_2H
#check SharpCubicCodeCompletion.replay_singleton_controls
#check SharpCubicCodeCompletion.thm_single

#print axioms SharpCubicCodeCompletion.thm_single_nonexceptional
#print axioms SharpCubicCodeCompletion.thm_single_exceptional_eq_impossible
#print axioms SharpCubicCodeCompletion.thm_single_exceptional_eq_cap4
#print axioms SharpCubicCodeCompletion.thm_single_exceptional_ne_bounds
#print axioms SharpCubicCodeCompletion.thm_single_sharp_2H
#print axioms SharpCubicCodeCompletion.replay_singleton_controls
#print axioms SharpCubicCodeCompletion.thm_single

-- === 9. `Cap2PolyTime.lean` (`thm:complexity` Part 1) ===
#check SharpCubicCodeCompletion.cap2_reconstruct_polyTime
#check SharpCubicCodeCompletion.cap2_decide_polyTime
#check SharpCubicCodeCompletion.cap2_inP
#check SharpCubicCodeCompletion.cap2_reconstruct_sound

#print axioms SharpCubicCodeCompletion.cap2_reconstruct_polyTime
#print axioms SharpCubicCodeCompletion.cap2_decide_polyTime
#print axioms SharpCubicCodeCompletion.cap2_inP
#print axioms SharpCubicCodeCompletion.cap2_reconstruct_sound

-- === 10. `Cap3Hardness.lean` (`thm:complexity` Part 2 & `thm:cubic-hardness`) ===
#check SharpCubicCodeCompletion.binaryCap3_inNP
#check SharpCubicCodeCompletion.binaryCap3UDMarkers23_inNP
#check SharpCubicCodeCompletion.graphToCap3Dict_markers
#check SharpCubicCodeCompletion.graphToCap3Dict_isCode
#check SharpCubicCodeCompletion.graphToCap3_correct
#check SharpCubicCodeCompletion.isPolyTimeFn_graphToCap3Map
#check SharpCubicCodeCompletion.graphToCap3Map_promises
#check SharpCubicCodeCompletion.graph3Colorable_to_binaryCap3
#check SharpCubicCodeCompletion.graph3Colorable_to_binaryCap3UDMarkers23
#check SharpCubicCodeCompletion.binaryCap3_npHard
#check SharpCubicCodeCompletion.binaryCap3_npComplete
#check SharpCubicCodeCompletion.binaryCap3UDMarkers23_npHard
#check SharpCubicCodeCompletion.binaryCap3UDMarkers23_npComplete
#check SharpCubicCodeCompletion.replay_graph_controls

#print axioms SharpCubicCodeCompletion.binaryCap3_inNP
#print axioms SharpCubicCodeCompletion.binaryCap3UDMarkers23_inNP
#print axioms SharpCubicCodeCompletion.graphToCap3Dict_markers
#print axioms SharpCubicCodeCompletion.graphToCap3Dict_isCode
#print axioms SharpCubicCodeCompletion.graphToCap3_correct
#print axioms SharpCubicCodeCompletion.isPolyTimeFn_graphToCap3Map
#print axioms SharpCubicCodeCompletion.graphToCap3Map_promises
#print axioms SharpCubicCodeCompletion.graph3Colorable_to_binaryCap3
#print axioms SharpCubicCodeCompletion.graph3Colorable_to_binaryCap3UDMarkers23
#print axioms SharpCubicCodeCompletion.binaryCap3_npHard
#print axioms SharpCubicCodeCompletion.binaryCap3_npComplete
#print axioms SharpCubicCodeCompletion.binaryCap3UDMarkers23_npHard
#print axioms SharpCubicCodeCompletion.binaryCap3UDMarkers23_npComplete
#print axioms SharpCubicCodeCompletion.replay_graph_controls

-- === 10b. `VarAlphaCap3NP.lean` (`thm:complexity` variable-alphabet cap-3 NP-completeness) ===
#check SharpCubicCodeCompletion.card_cap3_words_le_fin
#check SharpCubicCodeCompletion.isPolyTimeFn_natPowUnary
#check SharpCubicCodeCompletion.isPolyTimeFn_varAlphaCap3Verify
#check SharpCubicCodeCompletion.varAlphaCap3_inNP
#check SharpCubicCodeCompletion.isPolyTimeFn_binDictToVarAlpha
#check SharpCubicCodeCompletion.binaryCap3_to_varAlphaCap3
#check SharpCubicCodeCompletion.binaryCap3UDMarkers23_to_varAlphaCap3
#check SharpCubicCodeCompletion.graph3Colorable_to_varAlphaCap3
#check SharpCubicCodeCompletion.varAlphaCap3_npHard
#check SharpCubicCodeCompletion.varAlphaCap3_npComplete

#print axioms SharpCubicCodeCompletion.card_cap3_words_le_fin
#print axioms SharpCubicCodeCompletion.isPolyTimeFn_natPowUnary
#print axioms SharpCubicCodeCompletion.isPolyTimeFn_varAlphaCap3Verify
#print axioms SharpCubicCodeCompletion.varAlphaCap3_inNP
#print axioms SharpCubicCodeCompletion.isPolyTimeFn_binDictToVarAlpha
#print axioms SharpCubicCodeCompletion.binaryCap3_to_varAlphaCap3
#print axioms SharpCubicCodeCompletion.binaryCap3UDMarkers23_to_varAlphaCap3
#print axioms SharpCubicCodeCompletion.graph3Colorable_to_varAlphaCap3
#print axioms SharpCubicCodeCompletion.varAlphaCap3_npHard
#print axioms SharpCubicCodeCompletion.varAlphaCap3_npComplete

-- === 11. Umbrella Bundles (`SharpCubicCodeCompletion.lean`) ===
#check SharpCubicCodeCompletion.thm_complexity
#check SharpCubicCodeCompletion.thm_cubic_hardness

#print axioms SharpCubicCodeCompletion.thm_complexity
#print axioms SharpCubicCodeCompletion.thm_cubic_hardness
