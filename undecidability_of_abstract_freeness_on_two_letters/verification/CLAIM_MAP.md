# Claim map

Source report: *Abstract freeness, finite presentability, and growth in free associative algebras*, [public r4](https://github.com/egilburg/aimath/blob/2338deb3d32a7c1e2fdc067958a61c13ead26324/abstract_freeness/undecidability_of_abstract_freeness_on_two_letters/undecidability_of_abstract_freeness_on_two_letters.pdf).

All 16 Comparator endpoints live in [Challenge.lean](../Challenge.lean) (Mathlib-only statement file) and [Solution.lean](../Solution.lean) (namespace `AbstractFreenessFullPalomar`), backed by the ported `DecidingAbstractFreenessFull` library (`DecidingAbstractFreenessFull.lean` and 22 modules under `DecidingAbstractFreenessFull/`). [Audit.lean](../Audit.lean) additionally checks all 174 original `r4` library declarations plus the 3 concrete fixture endpoints from `r4`'s `StatementCheck.lean` (`core_path_coordinate_check`, `affine_closing_slot_check`, `affine_coefficient_bit_length_check`) — 193 transitive axiom checks total.

## Scope of the general results

The table below lists the 16 statements compared by the independent kernels. Several are special cases. The general statements are proved in the Lean library and checked by [Audit.lean](../Audit.lean). The report includes the printed types and transitive axiom lists in `verification/DECLARATIONS.txt`. The section numbers below refer to the PDF.

- **Theorem 1, Sections 2, 4 and 6.** The homogeneous two-letter statement follows from `pi01_complete_free_two_letter_homog` over each effective field. For fixed finite fields, `decidable_bounded_deg_of_fintype` gives a decision for each fixed bound. For every prime p, `undecidable_uniform_finExt_bounded_deg` and `pi01_complete_free_uniform_finExt` treat varying extensions of the prime field. The corresponding comparisons for extensions take p = 2.
- **Theorem 2, Sections 2 and 8.** On two letters over any effective field, see `sigma02_complete_fp_two_letter_homog`, `sigma02_complete_ratHilbert_two_letter_homog`, `sigma02_complete_algHilbert_two_letter_homog` and `sigma02_sep_two_letter_homog_nonfree_promised`. For each infinite effective field and each prime p respectively, [the two fixed-bound theorems](../DecidingAbstractFreenessFull.lean) `full_theorem_two_bounded_deg_infinite` and `full_theorem_two_uniform_finExt` give a common degree bound for all three predicates and a reduction with nonfree outputs. The compared instances use 𝔽₂, ℚ and extensions of 𝔽₂, respectively.
- **Binary quadratics, Section 5.** `binary_quad_classification_with_free_basis` and `rational_filteredHilbert_deg_two_two_letter` apply over any field. `computable_decider_fp_deg_two_two_letter` uses an effective field. These statements allow inhomogeneous inputs.
- **Propositions 3 and 5, Sections 3 and 7.** `weighted_rewrite_displayed_freeBasis` works over any field in each positive rank under determinism and one-cell acyclicity. The presentation and growth results require determinism and allow one-cell cycles. See `weighted_cycle_canonical_relations`, `weighted_cycle_relation_lower_bound`, `weighted_cycle_minimal_relations_realization`, `weighted_fp_iff_finite_nonzero_cycles` and `weighted_reciprocal_hilbertSeries`. The comparisons use ranks two and one over ℚ.
- **Corollary 4, Section 4.** The two named library results in the table concern the actual lists `pcp12RelationInput` and their binary encodings over every effective field. A computable length function composes with any proposed bound on length to give a bound on the input code.
- **Proposition 6, Section 7.** `prop6_oneMarker_presentations` treats every finite tape alphabet over any field, including the counts and weights of the relations. See also `oneMarker_minimal_presentation` and `prop6_binaryCubic_specialization`. The comparisons use one tape letter over ℚ and the binary cubic encoding over 𝔽₂.

## Compared statements

| Report claim | Comparator endpoint (`AbstractFreenessFullPalomar`) | Backing declaration (`DecidingAbstractFreenessFull`) | Notes |
|---|---|---|---|
| **Theorem 1** (PDF §2) | `freeness_endpoint` | `least_undecidable_degree_ge_three`, `undecidable_free_two_letter`, `decidable_free_one_letter`, `free_of_deg_le_one`, `undecidable_free_varAlph_quadBinom_codim12`, `computable_decider_quad_codim_le_one` | Sharp freeness cutoffs over every effective field `K`. |
| **Theorem 1** (PDF §§2 and 6) | `fixed_and_varying_fields` | `decidable_bounded_deg_of_fintype`, `undecidable_uniform_finExt_bounded_deg` | Decidable for every degree over fixed `𝔽₂`; undecidable for a fixed degree across varying extensions of `𝔽₂`. |
| **Theorem 1** (PDF §6) | `pi01_completeness_endpoint` | `pi01_complete_free_varAlph_quadBinom_codim12`, `pi01_complete_free_two_letter_homog`, `pi01_complete_free_bounded_deg_infinite`, `pi01_complete_free_uniform_finExt` | `Π⁰₁`-completeness of homogeneous freeness in four regimes, taking p = 2 for varying extensions. |
| **Theorem 2** (PDF §2 & §8) | `quadratic_growth_endpoint` | `sigma02_complete_*_varAlph_homog_deg2`, `sigma02_sep_varAlph_quadBinom_nonfree_promised` | `Σ⁰₂`-completeness and nonfree-promised separation of FP, rationality, and algebraicity in variable degree-2 alphabets. |
| **Theorem 2** (PDF §8) | `binary_growth_f2` | `sigma02_complete_*_two_letter_homog`, `sigma02_sep_two_letter_homog_nonfree_promised` | `Σ⁰₂`-completeness and nonfree-promised separation on two letters over `𝔽₂`. |
| **Theorem 2** (PDF §8) | `bounded_growth_rat` | `full_theorem_two_bounded_deg_infinite` | Common fixed degree bound over `ℚ`. |
| **Theorem 2** (PDF §8) | `bounded_growth_varying_extensions` | `full_theorem_two_uniform_finExt` | Common fixed degree bound across varying extensions of `𝔽₂`. |
| **Theorem 2** (PDF §5) | `binary_quadratic_growth_f2` | `computable_decider_fp_deg_two_two_letter`, `rational_filteredHilbert_deg_two_two_letter` | Computable FP decider and filtered Hilbert-series rationality for degree-≤-2 binary inputs over `𝔽₂`. |
| **Section 5** (free binary quadratic basis) | `binary_quadratic_free_basis_rat` | `binary_quad_classification_with_free_basis` | Free binary quadratic inputs over `ℚ` admit an actual finite free basis compatible with the ambient degree filtration. |
| **Proposition 3** (PDF §3) | `weighted_cycle_endpoint` | `weighted_rewrite_displayed_freeBasis` | Rank-2 weighted one-marker rewrite criterion over `ℚ`. |
| **Proposition 5** (PDF §7) | `weighted_presentation_endpoint` | `weighted_cycle_canonical_relations`, `weighted_fp_iff_finite_nonzero_cycles`, `weighted_reciprocal_hilbertSeries` | Canonical core relations, FP equivalence, and reciprocal Hilbert series for scalar weights over `ℚ`. |
| **Proposition 5** (PDF §7) | `four_rule_presentation_f2` | `fourRuleExample_properties` | The four-rule example over `𝔽₂` is nonfree and has a minimal presentation with one relation. |
| **Proposition 6** (PDF §7) | `one_marker_endpoint` | `prop6_oneMarker_presentations` | One tape letter over `ℚ`, with relation counts and filtered growth. |
| **Proposition 6** (PDF §7) | `binary_cubic_endpoint` | `prop6_binaryCubic_specialization` | Binary cubic specialization over `𝔽₂` via prefix-code substitution. |
| **Corollary 4** (PDF §4 & App. A) | `relation_degree_endpoint` | `pcp12RelationInput`, `no_computable_relation_degree_bound_pcp12`, `no_computable_relation_degree_bound_pcp12_binary` | Existence of a reduction without a computable relation-degree bound over `𝔽₂`. The proof uses the 12-marker construction. |
| **Sections 4 and 7** | `pcp12_presentation_endpoint` | `pcp12ToCodim12`, `pcp12ToSignedTwoLetter`, `pcp12ToQuadBinom_*_iff`, `pcp12ToSignedTwoLetter_*_iff` | Existence of linked quadratic and binary reductions for freeness and finite presentability. The proof uses the 12-marker construction. |

Additional fixture endpoints from `r4`'s `StatementCheck.lean` audited in `Audit.lean`:
- `core_path_coordinate_check` (empty-context kernel vector and bimodule quotient coordinate).
- `affine_closing_slot_check` (fixed generator slot and coefficients `1`, `1`, `m - 2` of the affine closing rule).
- `affine_coefficient_bit_length_check` (signed bit-length bound `Nat.size (m + 2) + 1`).

All 174 original `r4` audit declarations from `Audit.lean` remain verified unchanged in `Audit.lean` (including the ring-isomorphism equivalence and theorems `isFreeRingSubalgebra_iff_isFreeAlgSubalgebra`, `undecidable_free_ring_two_letter`, `decidable_free_ring_one_letter`, `oneMarker_isFreeRing_iff`, `binaryCubic_isFreeRing_iff`, and `oneMarker_minimal_presentation`).
