A Counterexample to De Felice's Problem on Factorizing Codes
Revision r6 · 25 December 2026 · CC BY 4.0

For every finite q-letter alphabet with q >= 2, the exact minimum among
positively factorizing counterexamples to De Felice's Problem 3.1 is
1 + 12(q - 1). Lean verifies the universal lower bound for all finite maximal
positively factorizing codes (without assuming a single-letter codeword) and an
attaining witness for every prescribed letter, in both positive and integral
shared-factor substitution regimes and both orientations. The unary singleton
case, uniqueness of the normalized binary witness factors, De Felice's
two-term-factor theorem, and the 3 x 3 reduction are also verified.

The report PDF contains the written proofs. See
verification/BUILD_AND_AUDITS.txt for build and replay commands and
verification/CLAIM_MAP.txt for the precise Lean coverage. This edition
replaces the bundled r5 Lean 4.33.1 supplement with links to the standalone
Lean 4.37.1 proof project at:
https://github.com/egilburg/aimath/tree/2fab797ab893d70eb2aca65cee3055b1ad269830/defelice_factorizing_codes_with_a_letter
No human expert review is recorded.

For citation use citation.bib. See CORRECTIONS.txt for versioned corrections.
LICENSE.txt gives the full license and THIRD_PARTY_NOTICES.txt gives its scope.

Previous public edition r5
https://github.com/egilburg/aimath/tree/defelice_factorizing_codes_with_a_letter-r5/defelice_factorizing_codes_with_a_letter

Archived edition
https://github.com/egilburg/aimath/tree/defelice_factorizing_codes_with_a_letter-r6/defelice_factorizing_codes_with_a_letter
