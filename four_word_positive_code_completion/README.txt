A sharp four-word obstruction to positive code completion
=========================================================

Edition r3, 25 December 2026.

Four prescribed words admit an ordinary finite maximal completion over every
finite alphabet containing two distinct letters, and forbid bijective positive
decomposition in every code extending them. The minimum size is four using the
cited small-code theorem. The cut obstruction is sharp at depth six.

Revision r3 carries over the mathematical statements, proofs, examples, and
bibliography of r2 unchanged, updates the disclosure template, and replaces the
bundled Lean 4.33.1 supplement with links to the standalone Lean 4.37.1 proof
project at commit cc8bc2acb329984d563a93e91ade985a69b3c936:
https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/four_word_positive_code_completion

The standalone Lean project verifies the minimum-size deduction with
SmallCodeCompletion A as an explicit hypothesis. The external three-word
completion theorem and the cited prescribed-length bounds are proved in
Christophe Cordero's repository and are outside that local proof closure.

Read the PDF or rebuild it from the package root with sh build_report.sh.
Verification summaries are in verification/BUILD_AND_AUDITS.txt,
verification/CLAIM_MAP.txt, and verification/PROVENANCE.json.

The project-controlled report files are licensed CC BY 4.0. See
LICENSE.txt and THIRD_PARTY_NOTICES.txt. Citation data are in citation.bib.

Archived edition
https://github.com/egilburg/aimath/tree/four_word_positive_code_completion-r3/four_word_positive_code_completion
