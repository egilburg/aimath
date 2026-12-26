# Claim map

Source report: *Abstract freeness, finite presentability, and growth in free associative algebras*, [public r4](https://github.com/egilburg/aimath/blob/2338deb3d32a7c1e2fdc067958a61c13ead26324/abstract_freeness/undecidability_of_abstract_freeness_on_two_letters/undecidability_of_abstract_freeness_on_two_letters.pdf).

All 16 Comparator endpoints live in [Challenge.lean](../Challenge.lean) (Mathlib-only statement file) and [Solution.lean](../Solution.lean) (namespace `AbstractFreenessFullPalomar`), backed by the ported `DecidingAbstractFreenessFull` library (`DecidingAbstractFreenessFull.lean` and 22 modules under `DecidingAbstractFreenessFull/`). [Audit.lean](../Audit.lean) additionally checks all 174 original `r4` library declarations plus the 3 concrete fixture endpoints from `r4`'s `StatementCheck.lean` (`core_path_coordinate_check`, `affine_closing_slot_check`, `affine_coefficient_bit_length_check`) — 193 transitive axiom checks total.

Note on section numbering: in the rendered PDF, Section 1 is *Document status and AI disclosure*, so manuscript §§1–7 appear as Sections 2–8 (Appendices A–C unchanged).

| Report claim | Comparator endpoint (`AbstractFreenessFullPalomar`) | Backing declaration (`DecidingAbstractFreenessFull`) | Notes |
|---|---|---|---|
| **Theorem 1** (ms §1 / PDF §2) | `freeness_endpoint` | `least_undecidable_degree_ge_three`, `undecidable_free_two_letter`, `decidable_free_one_letter`, `free_of_deg_le_one`, `undecidable_free_varAlph_quadBinom_codim12`, `computable_decider_quad_codim_le_one` | Sharp freeness cutoffs over every effective field `K`. |
| **Theorem 1** (ms §1 & §5 / PDF §2 & §6) | `fixed_and_varying_fields` | `decidable_bounded_deg_of_fintype`, `undecidable_uniform_finExt_bounded_deg` | Decidable for every degree over fixed `𝔽₂`; undecidable for a fixed degree across varying extensions of `𝔽₂`. |
| **Theorem 1 / §5** (PDF §6) | `pi01_completeness_endpoint` | `pi01_complete_free_varAlph_quadBinom_codim12`, `pi01_complete_free_two_letter_homog`, `pi01_complete_free_bounded_deg_infinite`, `pi01_complete_free_uniform_finExt` | `Π⁰₁`-completeness of homogeneous freeness across all four regimes. |
| **Theorem 2** (ms §1 & §7 / PDF §2 & §8) | `quadratic_growth_endpoint` | `sigma02_complete_*_varAlph_homog_deg2`, `sigma02_sep_varAlph_quadBinom_nonfree_promised` | `Σ⁰₂`-completeness and nonfree-promised separation of FP, rationality, and algebraicity in variable degree-2 alphabets. |
| **Theorem 2** (ms §7 / PDF §8) | `binary_growth_f2` | `sigma02_complete_*_two_letter_homog`, `sigma02_sep_two_letter_homog_nonfree_promised` | `Σ⁰₂`-completeness and nonfree-promised separation on two letters over `𝔽₂`. |
| **Theorem 2** (ms §7 / PDF §8) | `bounded_growth_rat` | `full_theorem_two_bounded_deg_infinite` | Common fixed degree bound over `ℚ`. |
| **Theorem 2** (ms §7 / PDF §8) | `bounded_growth_varying_extensions` | `full_theorem_two_uniform_finExt` | Common fixed degree bound across varying extensions of `𝔽₂`. |
| **Theorem 2** (ms §4 / PDF §5) | `binary_quadratic_growth_f2` | `computable_decider_fp_deg_two_two_letter`, `rational_filteredHilbert_deg_two_two_letter` | Computable FP decider and filtered Hilbert-series rationality for degree-≤-2 binary inputs over `𝔽₂`. |
| **§4** (PDF §5, free binary quadratic basis) | `binary_quadratic_free_basis_rat` | `binary_quad_classification_with_free_basis` | Free binary quadratic inputs over `ℚ` admit an actual finite free basis compatible with the ambient degree filtration. |
| **Proposition 3** (ms §2 / PDF §3) | `weighted_cycle_endpoint` | `weighted_rewrite_displayed_freeBasis` | Rank-2 weighted one-marker rewrite criterion over `ℚ`. |
| **Proposition 5** (ms §6 / PDF §7) | `weighted_presentation_endpoint` | `weighted_cycle_canonical_relations`, `weighted_fp_iff_finite_nonzero_cycles`, `weighted_reciprocal_hilbertSeries` | Canonical core relations, FP equivalence, and reciprocal Hilbert series for scalar weights over `ℚ`. |
| **Proposition 5** (ms §6 / PDF §7) | `four_rule_presentation_f2` | `fourRuleExample_properties` | Minimal four-rule nonfree finitely presented example over `𝔽₂`. |
| **Proposition 6** (ms §6 / PDF §7) | `one_marker_endpoint` | `prop6_oneMarker_presentations` | One-marker presentations, exact relation counts, and filtered growth over `ℚ`. |
| **Proposition 6** (ms §6 / PDF §7) | `binary_cubic_endpoint` | `prop6_binaryCubic_specialization` | Binary cubic specialization over `𝔽₂` via prefix-code substitution. |
| **Corollary 4** (ms §3 & App. A / PDF §4 & App. A) | `relation_degree_endpoint` | `pcp12RelationInput`, `no_computable_relation_degree_bound_pcp12`, `no_computable_relation_degree_bound_pcp12_binary` | No computable relation-degree bound for the exact 12-marker PCP outputs over `𝔽₂`. |
| **§3 & §6** (PDF §4 & §7) | `pcp12_presentation_endpoint` | `pcp12ToCodim12`, `pcp12ToSignedTwoLetter`, `pcp12ToQuadBinom_*_iff`, `pcp12ToSignedTwoLetter_*_iff` | Exact 12-marker PCP reductions for both abstract freeness and finite presentability. |

Additional fixture endpoints from `r4`'s `StatementCheck.lean` audited in `Audit.lean`:
- `core_path_coordinate_check` (empty-context kernel vector and bimodule quotient coordinate).
- `affine_closing_slot_check` (fixed generator slot and coefficients `1`, `1`, `m - 2` of the affine closing rule).
- `affine_coefficient_bit_length_check` (signed bit-length bound `Nat.size (m + 2) + 1`).

All 174 original `r4` audit declarations from `Audit.lean` remain verified unchanged in `Audit.lean` (including the ring-isomorphism equivalence and theorems `isFreeRingSubalgebra_iff_isFreeAlgSubalgebra`, `undecidable_free_ring_two_letter`, `decidable_free_ring_one_letter`, `oneMarker_isFreeRing_iff`, `binaryCubic_isFreeRing_iff`, and `oneMarker_minimal_presentation`).
