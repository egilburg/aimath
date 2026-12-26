# Claim map

Source report: *Recognizing abstractly free subalgebras*, [public r4](https://github.com/egilburg/aimath/blob/2338deb3d32a7c1e2fdc067958a61c13ead26324/abstract_freeness/deciding_abstract_freeness/deciding_abstract_freeness_in_free_associative_algebras.pdf).

All 10 Comparator endpoints live in [Challenge.lean](../Challenge.lean) (Mathlib-only statement file) and [Solution.lean](../Solution.lean) (namespace `DecidingAbstractFreenessPalomar`), backed by the ported `DecidingAbstractFreeness` library (`DecidingAbstractFreeness.lean` and 9 modules under `DecidingAbstractFreeness/`). [Audit.lean](../Audit.lean) additionally checks all 40 original `r4` library declarations across Sections 2–5 and the Appendix (50 transitive axiom checks total).

Note on section numbering: in the rendered PDF, Section 1 is *Document status and AI disclosure*, so the numbered mathematical results appear in Sections 2–5 and the Appendix.

| Report claim | Comparator endpoint (`DecidingAbstractFreenessPalomar`) | Backing declaration (`DecidingAbstractFreeness`) | Notes |
|---|---|---|---|
| **Main Theorem** (Section 2, general cutoff) | `main_theorem` | `focused_main_theorem` (`DecidingAbstractFreeness.lean`) | Over any effective field `K` and fixed finite nonempty alphabet `A`, abstract freeness is computable if `\|A\| = 1` and undecidable if `\|A\| ≥ 2` even for homogeneous inputs, for both `K`-algebra and unital ring isomorphism (arbitrary free-basis universe `w`). |
| **Abstract & Section 2** (`𝔽₂` specialization) | `main_f2_concrete` | `focused_main_theorem`, `instEffectiveFieldFintype` | Concrete specialization over `ZMod 2` (`𝔽₂`) on `Fin 1`, `Fin 2`, `Fin 3` without assuming `EffectiveField`. |
| **Section 2** (`ℚ` specialization) | `main_rat_concrete` | `focused_main_theorem`, `instEffectiveFieldRat` | Concrete specialization over `ℚ` on `Fin 1`, `Fin 2`, `Fin 3` without assuming `EffectiveField`. |
| **Section 2** (ring vs algebra isomorphism) | `ring_iso_iff_alg_iso` | `isFreeRingSubalgebra_iff_isFreeAlgSubalgebra` (`FreeAlgBasics.lean`) | Over any field `K`, unital ring isomorphism `R ≃+* K⟨B⟩` is equivalent to `K`-algebra isomorphism `R ≃ₐ[K] K⟨B⟩`. |
| **Section 2** (`{x, x²}` example) | `example_x_xSq_free` | `example_x_xSq_free` (`TwelveMarkerPCP.lean`) | `{x, x²}` generates all of `K[x]` and is abstractly free on one generator. |
| **Lemma** (Section 3, cycle criterion) | `cycle_criterion_lemma` | `quadratic_rewrite_displayed_freeBasis`, `quadratic_rewrite_criterion` (`RewriteCriterion.lean`) | For a finite deterministic 1-cell-acyclic unweighted one-marker rewrite system, abstract freeness ↔ injectivity on displayed generators ↔ no directed cycles. |
| **Section 3** (1-cell acyclicity necessity) | `one_cell_acyclic_necessary` | `oneCell_acyclic_necessary` (`RewriteCriterion.lean`) | Counterexample showing that dropping 1-cell acyclicity allows a deterministic system with a 1-cell cycle to generate a free algebra. |
| **Section 4** (Post correspondence) | `binary_pcp_undecidable` | `not_computablePred_hasBinaryPCPSolution` (`BinaryPCP.lean`) | Self-contained proof of undecidability of nonempty binary Post correspondence from Mathlib's halting predicate. |
| **Section 4 & Appendix** (12-marker verifier & binary encoding) | `pcp12_verifier_and_reduction` | `pcpStateEquiv`, `pcp12WRS_*`, `computable_pcp12ToSignedTwoLetter`, `pcp12ToSignedTwoLetter_*` (`PCPVerifierMachine.lean`, `TwelveMarkerPCP.lean`) | Verifies all 16 Appendix transition rows, `\|Z\| = 12`, determinism, 1-cell acyclicity, `≥ 3` tape cells per cycle, cycle/freeness equivalence, and computable degree-`k`/`2k` homogeneous binary encoding with coefficients `1, -1`. |
| **Section 4** (`\|A\| ≥ 2` embedding) | `pcp_homog_reduction_of_two_le_card` | `pcp12_homog_reduction_of_two_le_card` (`TwelveMarkerPCP.lean`) | Computable homogeneous many-one reduction from nonempty binary PCP into `K⟨A⟩` for any effective field `K` and fixed finite alphabet `\|A\| ≥ 2`. |

Additional library declarations audited in `Audit.lean`:
- Section 2 (`FreeAlgBasics.lean`, `Computability.lean`): `isFreeAlgSubalgebra_iff_exists_fin_basis`, `instEffectiveFieldRat`, `instEffectiveFieldFintype`.
- Section 4 (`FreeAlgBasics.lean`, `PCPVerifierMachine.lean`, `TwelveMarkerPCP.lean`): `binaryHomogEmbed_injective`, `RawPoly.mapAlph`, `adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq`, `undecidable_free_homog_of_two_le_card`, `undecidable_free_ring_homog_of_two_le_card`, `undecidable_free_of_two_le_card`, `undecidable_free_ring_of_two_le_card`.
- Section 5 (`UnaryAlgorithm.lean`, `TwelveMarkerPCP.lean`): `decidable_free_one_letter`, `decidable_free_of_card_eq_one`, `decidable_free_ring_of_card_eq_one`, `stabHNF`, `stabHNF_coord_mem_iff`, `stabHNF_list_mem_iff`, `minMonicRel`, `minMonicRel_spec`, `inAdjoinPoly`, `inAdjoinPoly_eq_true_iff`, `unaryFreeDecider`, `unaryFreeDeciderSome`, `computable_unaryFreeDecider`, `unaryFreeDecider_iff`. Note that Section 5 prose describes computing quotient coordinates via Smith normal form, while `UnaryAlgorithm.lean` computes the stabilized `K[t]`-submodule via upper-triangular Hermite normal form and Gaussian elimination to establish the identical decidability theorem.

Unformalized scope:
- External literature comparisons (Umirbaev 1993, Casapenko 2002, univariate SAGBI references Robbiano–Sweedler 1990 and Assi–García-Sánchez–Micale 2017, and the earlier unrestricted binary theorem by Astra 6.2 / Opus 5.5 under Christophe Cordero's supervision).
