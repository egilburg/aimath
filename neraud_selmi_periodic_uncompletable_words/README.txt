A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words
Revision r4 · 1 December 2026 · CC BY 4.0

A height-five binary prefix code refutes the Néraud–Selmi repeated-separator
conjecture. Height five is minimal at delay zero over every finite alphabet
with at least two letters. For the displayed example, the respective minima
for separator length, period length and ordinary missing-factor length
are 6, 11 and 20.

This revision constructs a binary prefix code and root at each height
k >= 88 with an exact minimum repeated gap of 10k/9 + O(1). The lower bound
survives when only one admissible root is available, ruling out every
uniform k+C cap. With varying gaps, O(log(k+1)) distinct strings of length
at most 2k-1 suffice for each prescribed root of any finite-delay code.
At most two suffice under finite delay in both directions.

The report PDF contains the written proofs and finite calculations. See
verification/BUILD_AND_AUDITS.txt for build and replay commands and
verification/CLAIM_MAP.txt for the precise verification scope. Lean checks
the explicit height-five counterexample. No human expert review is recorded.

For citation use citation.bib. See CORRECTIONS.txt for versioned corrections.
LICENSE.txt gives the full license and THIRD_PARTY_NOTICES.txt gives its scope.

Earlier public edition r2:
https://github.com/egilburg/aimath/tree/neraud_selmi_periodic_uncompletable_words-r2/neraud_selmi_periodic_uncompletable_words
