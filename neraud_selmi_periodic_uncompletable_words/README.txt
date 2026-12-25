A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words
Revision r6 · 25 December 2026 · CC BY 4.0

A height-five binary prefix code refutes the Néraud–Selmi repeated-separator
conjecture. Height five is minimal at delay zero over every finite alphabet
with at least two letters. For the displayed example, the respective minima
for separator length, period length and ordinary missing-factor length
are 6, 11 and 20.

The report constructs a binary prefix code and root at each height
k >= 88 with an exact minimum repeated gap of 10k/9 + O(1). The lower bound
survives when only one admissible root is available, ruling out every
uniform k+C cap. With varying gaps, O(log(k+1)) distinct strings of length
at most 2k-1 suffice for each prescribed root of any finite-delay code.
At most two suffice under finite delay in both directions.

The report PDF contains the written proofs and finite calculations. See
verification/BUILD_AND_AUDITS.txt for build and replay commands and
verification/CLAIM_MAP.txt for the precise Lean coverage. This edition
replaces the bundled r5 Lean 4.33.1 supplement with links to the standalone
Lean 4.37.1 proof project at:
https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/neraud_selmi_periodic_uncompletable_words
No human expert review is recorded.

For citation use citation.bib. See CORRECTIONS.txt for versioned corrections.
LICENSE.txt gives the full license and THIRD_PARTY_NOTICES.txt gives its scope.

Previous public edition r5
https://github.com/egilburg/aimath/tree/neraud_selmi_periodic_uncompletable_words-r5/neraud_selmi_periodic_uncompletable_words

Archived edition
https://github.com/egilburg/aimath/tree/neraud_selmi_periodic_uncompletable_words-r6/neraud_selmi_periodic_uncompletable_words
