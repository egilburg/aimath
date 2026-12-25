# Aimath

AI-generated mathematical reports. Some reports include reproducible Lean verification.

- [Published reports and their significance](SUMMARY.md)
- [Release history and edition tags](RELEASES.txt)
- [Corrections and discussion](https://github.com/egilburg/aimath/issues)

Each report package includes a PDF, editable TeX, references, build instructions, citation and license information, and verification records. Reports with Lean verification identify the focused sources and pinned dependencies in the edition archive or on the [Lean branch](https://github.com/egilburg/aimath/tree/lean). The verification records describe the propositions and assumptions checked for each edition.

The r5 edition of [*Exact mortality at half rank*](https://github.com/egilburg/aimath/tree/exact_half_rank_mortality-r5/exact_half_rank_mortality) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/3c426336e649a9cb3237216c57b1bcdca2762124/exact_half_rank_mortality).

The r3 edition of [*A counterexample to the commutative equivalence conjecture*](https://github.com/egilburg/aimath/tree/commutative_equivalence_counterexample-r3/commutative_equivalence_counterexample) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/7728acbdecb16ac9e98afe4f18b38822e0401f46/commutative_equivalence_counterexample) of both theorems and Corollary 3.

The [report on commutatively prefix powers](https://github.com/egilburg/aimath/tree/commutative_prefix_powers-r1/commutative_prefix_powers) includes a [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/756b58aef7edfb6d5d2fd7a2ec0bc7554f40b89e/commutative_prefix_powers) of all three theorems, including failure at every positive exponent for a single complete binary code.

The r4 edition of [*Completing codes in periodic shifts*](https://github.com/egilburg/aimath/tree/completing_codes_in_periodic_shifts-r4/completing_codes_in_periodic_shifts) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/completing_codes_in_periodic_shifts) of Theorem 1, Lemma 3, the Section 5 length bounds, Corollary 4, and both examples.

The r6 edition of [*A binary transfer for ordered factorizations and a five-factor overlap bound*](https://github.com/egilburg/aimath/tree/binary_transfer_for_ordered_factorizations-r6/binary_transfer_for_ordered_factorizations) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/binary_transfer_for_ordered_factorizations) of Theorems 1 and 2, the stability criterion, the four-letter and binary examples, unary minimality, and overlap pullback.

The r3 edition of [*A sharp four-word obstruction to positive code completion*](https://github.com/egilburg/aimath/tree/four_word_positive_code_completion-r3/four_word_positive_code_completion) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/four_word_positive_code_completion) of Theorem 1 (with the minimum-of-four deduction conditional on `SmallCodeCompletion A`), the factorization equivalence, the six-letter cut obstruction, Li's 111-word binary completion and alphabet enlargement, unary necessity, sign minimality, and depth-five consistency.

The r5 edition of [*Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids*](https://github.com/egilburg/aimath/tree/mortality-r5/mortality) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/mortality) of the minimum-rank and mortality bounds over `ℝ` and `ℚ`, the sharp planar threshold four, invariant-flag bounds and sharp small-factor blocks, the bounded individually periodic planar counterexample, and cubic-size minimum-rank straight-line programs.

The r6 edition of [*A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words*](https://github.com/egilburg/aimath/tree/neraud_selmi_periodic_uncompletable_words-r6/neraud_selmi_periodic_uncompletable_words) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/neraud_selmi_periodic_uncompletable_words) of Theorem 1, Lemmas 2–3, Corollary 4, Theorem 5, Corollary 6, Theorem 7 with its unique-root saturation and uniform `k + C` refutation, Theorem 8 for finite-delay codes, and both appendix certificates (including the height-87 endpoint and exact onset 88).

The r6 edition of [*A Counterexample to De Felice's Problem on Factorizing Codes*](https://github.com/egilburg/aimath/tree/defelice_factorizing_codes_with_a_letter-r6/defelice_factorizing_codes_with_a_letter) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/2fab797ab893d70eb2aca65cee3055b1ad269830/defelice_factorizing_codes_with_a_letter) of Theorem 1 (sharp minimum `1 + 12(q - 1)` for every finite alphabet `q >= 2` in both positive and integral substitution regimes, attained for every prescribed letter, plus the unary singleton boundary), the 13-word binary witness, Lemma 2 (normalized integral factor uniqueness), De Felice's two-term-factor theorem, and the `3 x 3` factor reduction.

The r5 edition of [*Recognizing abstractly free subalgebras*](https://github.com/egilburg/aimath/tree/deciding_abstract_freeness-r5/abstract_freeness/deciding_abstract_freeness) links to the [standalone Lean 4.37.1 proof](https://github.com/egilburg/aimath/tree/27b8ca66409f3594095fb91db69469d00b84e16e/deciding_abstract_freeness) of the Main Theorem (sharp alphabet cutoff over every effective field, decidable for `|A| = 1` and undecidable for `|A| >= 2` even on homogeneous inputs, for both `K`-algebra and unital ring isomorphism), the `𝔽₂` and `ℚ` specializations, the `{x, x²}` example, the Section 3 cycle criterion lemma and one-cell acyclicity necessity, self-contained binary Post correspondence undecidability, the 12-marker verifier with all 16 Appendix transition rows, the homogeneous degree-`k`/`2k` binary encoding and `|A| >= 2` embedding, and the unary decision procedure.

The reports are project artifacts for inspection and reproduction. Each opens with a document status and AI disclosure section and credits prior work in the text and bibliography.

[CC BY 4.0](LICENSE.txt) applies to rights that can be granted. Each package records its third-party notices and license exceptions.
