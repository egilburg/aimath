import ShorAndStrongTriangle

/-!
# Verification Audit for `ShorAndStrongTriangle`

Comprehensive type-check (`#check`) and transitive axiom audit (`#print axioms`) across
all 8 numbered results of *Finite noncompletion of Shor's code and sharp triangle violations
for complete bayonet codes* (`shor_and_strong_triangle`):

1. **Lemma 1** (`BayonetCBC.lemma_1_necessary`)
2. **Lemma 2 & Cordero [Cor24, Thm 7.2]** (`CommonBorder.lemma_2_common_border`,
   `CommonBorder.cordero_multiplier_closure`)
3. **Lemma 3** (`ParityCore.lemma_3_parity`)
4. **Theorem 4** (`ParityObstruction.theorem_4_no_cbc_completion`,
   `ParityObstruction.theorem_4_no_finite_maximal_completion`)
5. **Corollary 5** (`ParityObstruction.corollary_5_shor_family`,
   `ParityObstruction.shor16_no_finite_maximal_completion`,
   `ParityObstruction.all_66_catalogue_codes_uncompletable`)
6. **Theorem 6** (`TriangleMain.theorem_6_below_72`, `TriangleMain.theorem_6_early_72`,
   `TriangleMain.theorem_6_early_72_witness`, `TriangleMain.theorem_6_excess_72`,
   `TriangleMain.theorem_6_excess_72_sharp`, `Order72Scaling.theorem_6_scaling`,
   `TriangleMain.theorem_6_triangle`, `TriangleMain.theorem_6_finite_maximal_order_ge_72`)
7. **Theorem 7** (`Order144Lower.theorem_7_upper`, `Order144Lower.theorem_7_lower`,
   `Order144Lower.theorem_7_144`, `Order144Lower.theorem_7_max_code_order_ge_144`,
   `Order144Lower.X2_max_code_order_ge_144`)
8. **Theorem 8** (`Cap4Main.theorem_8_cap4`, `Cap4Main.theorem_8_cap4_binary`)
-/

-- === Lemma 1 ===
#check @ShorAndStrongTriangle.lemma_1_necessary
#print axioms ShorAndStrongTriangle.lemma_1_necessary

-- === Lemma 2 & Cordero [Cor24, Thm 7.2] ===
#check @ShorAndStrongTriangle.lemma_2_common_border
#check @ShorAndStrongTriangle.cordero_multiplier_closure
#print axioms ShorAndStrongTriangle.lemma_2_common_border
#print axioms ShorAndStrongTriangle.cordero_multiplier_closure

-- === Lemma 3 ===
#check @ShorAndStrongTriangle.lemma_3_parity
#print axioms ShorAndStrongTriangle.lemma_3_parity

-- === Theorem 4 ===
#check @ShorAndStrongTriangle.theorem_4_no_cbc_completion
#check @ShorAndStrongTriangle.theorem_4_no_finite_maximal_completion
#print axioms ShorAndStrongTriangle.theorem_4_no_cbc_completion
#print axioms ShorAndStrongTriangle.theorem_4_no_finite_maximal_completion

-- === Corollary 5 (+ Shor's 16-word code & 66 Cordero catalogue codes) ===
#check @ShorAndStrongTriangle.corollary_5_shor_family_no_cbc
#check @ShorAndStrongTriangle.corollary_5_shor_family
#check @ShorAndStrongTriangle.shor16_no_cbc_completion
#check @ShorAndStrongTriangle.shor16_no_finite_maximal_completion
#check @ShorAndStrongTriangle.all_66_catalogue_codes_no_cbc
#check @ShorAndStrongTriangle.all_66_catalogue_codes_uncompletable
#print axioms ShorAndStrongTriangle.corollary_5_shor_family_no_cbc
#print axioms ShorAndStrongTriangle.corollary_5_shor_family
#print axioms ShorAndStrongTriangle.shor16_no_cbc_completion
#print axioms ShorAndStrongTriangle.shor16_no_finite_maximal_completion
#print axioms ShorAndStrongTriangle.all_66_catalogue_codes_no_cbc
#print axioms ShorAndStrongTriangle.all_66_catalogue_codes_uncompletable

-- === Theorem 6 (+ finite-maximal order >= 72 corollary) ===
#check @ShorAndStrongTriangle.theorem_6_below_72
#check @ShorAndStrongTriangle.theorem_6_below_72_shortLiteral
#check @ShorAndStrongTriangle.theorem_6_early_72
#check @ShorAndStrongTriangle.theorem_6_early_72_witness
#check @ShorAndStrongTriangle.theorem_6_excess_72
#check @ShorAndStrongTriangle.theorem_6_excess_72_sharp
#check @ShorAndStrongTriangle.theorem_6_scaling
#check @ShorAndStrongTriangle.theorem_6_triangle
#check @ShorAndStrongTriangle.theorem_6_finite_maximal_order_ge_72
#print axioms ShorAndStrongTriangle.theorem_6_below_72
#print axioms ShorAndStrongTriangle.theorem_6_below_72_shortLiteral
#print axioms ShorAndStrongTriangle.theorem_6_early_72
#print axioms ShorAndStrongTriangle.theorem_6_early_72_witness
#print axioms ShorAndStrongTriangle.theorem_6_excess_72
#print axioms ShorAndStrongTriangle.theorem_6_excess_72_sharp
#print axioms ShorAndStrongTriangle.theorem_6_scaling
#print axioms ShorAndStrongTriangle.theorem_6_triangle
#print axioms ShorAndStrongTriangle.theorem_6_finite_maximal_order_ge_72

-- === Theorem 7 ===
#check @ShorAndStrongTriangle.theorem_7_upper
#check @ShorAndStrongTriangle.theorem_7_lower
#check @ShorAndStrongTriangle.theorem_7_144
#check @ShorAndStrongTriangle.theorem_7_max_code_order_ge_144
#check @ShorAndStrongTriangle.X2_max_code_order_ge_144
#print axioms ShorAndStrongTriangle.theorem_7_upper
#print axioms ShorAndStrongTriangle.theorem_7_lower
#print axioms ShorAndStrongTriangle.theorem_7_144
#print axioms ShorAndStrongTriangle.theorem_7_max_code_order_ge_144
#print axioms ShorAndStrongTriangle.X2_max_code_order_ge_144

-- === Theorem 8 ===
#check @ShorAndStrongTriangle.theorem_8_cap4
#check @ShorAndStrongTriangle.theorem_8_cap4_binary
#print axioms ShorAndStrongTriangle.theorem_8_cap4
#print axioms ShorAndStrongTriangle.theorem_8_cap4_binary

-- === Auxiliary codehood & witness checks ===
#check @ShorAndStrongTriangle.shorFive_isCode
#check @ShorAndStrongTriangle.shor16_isCode
#check @ShorAndStrongTriangle.catalogue66_length
#check @Order72.complete_bayonet_code
#check @ShorAndStrongTriangle.Witness31.complete_bayonet_code
#check @Order144.complete_bayonet_code
#print axioms ShorAndStrongTriangle.shorFive_isCode
#print axioms ShorAndStrongTriangle.shor16_isCode
#print axioms ShorAndStrongTriangle.catalogue66_length
#print axioms Order72.complete_bayonet_code
#print axioms ShorAndStrongTriangle.Witness31.complete_bayonet_code
#print axioms Order144.complete_bayonet_code
