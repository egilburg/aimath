Groups of codes: Local degree and the Frobenius question
Revision r2 · 26 December 2026 · 8 pages
Source: github.com/egilburg/aimath
https://github.com/egilburg/aimath/tree/groups_of_codes_question_5-r2/groups_of_codes_question_5

Read groups_of_codes_question_5.pdf for the proofs and references.
The report answers Question 5 of Codes and Automata (p. 592). The authors
withdrew 5a after Liu’s counterexample. For 5b, assume that two noncommuting
words map into the H-class of an idempotent. On its fixed points the largest
degree for an n-word code is n−1 for n ≥ 1 and zero for the empty code.
For 5c, a finite maximal prefix code cannot have a Frobenius group of degree
at least four. The book’s degree-three example attains the boundary.

Verification and standalone Lean 4.37.1 proof
Read verification/CLAIM_MAP.txt for the scope and proof locations and
verification/PROVENANCE.json for dated checks and hashes. Revision r2 links
the standalone Lean 4.37.1 / Palomar formalization on the lean branch:
  Standalone Lean proof: https://github.com/egilburg/aimath/tree/6e6ceef650299e8ad0dd7df7f6f084a0cd89e628/groups_of_codes_question_5
  Lean claim map:        https://github.com/egilburg/aimath/blob/6e6ceef650299e8ad0dd7df7f6f084a0cd89e628/groups_of_codes_question_5/verification/CLAIM_MAP.md
  Comparator config:     groups_of_codes_question_5/comparator.json (8 targets)

All 8 Comparator targets in GroupsOfCodesQuestion5Palomar and 19 supporting
internal lemmas (27 transitive axiom checks in Audit.lean) pass with standard
Lean axioms {propext, Classical.choice, Quot.sound} and pass sandboxed
`lake comparator --paranoid` across six independent kernels. This AI-generated
report has written proofs, AI review, and Lean machine verification of the
encoded theorems. No independent human expert review was reported.
See Section 1 for the disclosure and CORRECTIONS.txt to report an error.

Rebuild from this directory
Use TeX Live with pdfLaTeX, Latin Modern and the PSNFSS fonts.
Keep disclosure.tex beside the main TeX file. The bibliography is inline.
Check the supplied files, then build into an empty build directory (two passes).

  sha256sum -c SHA256SUMS
  mkdir -p build
  TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build groups_of_codes_question_5.tex
  TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build groups_of_codes_question_5.tex
  cmp groups_of_codes_question_5.pdf build/groups_of_codes_question_5.pdf

Other TeX or font versions may change the PDF bytes. PUBLICATION.json
lists the payload. SHA256SUMS also covers PUBLICATION.json and omits itself.

Citation and license
Cite the title, revision, date and archive URL above. See citation.bib.
The contributed material is available under CC BY 4.0 (LICENSE.txt).
Give the source credit, link the license and identify changes.
The cited works retain their own rights. The book, corrections and articles
are cited only. TeX Live, its packages and fonts retain their upstream
licenses. See the TeX Live distribution and package manuals for notices.
The PDF embeds font subsets. Latin Modern is distributed under the GUST
Font License, Nimbus Sans L (© 1999 URW++ Design & Development) under
the terms of the TeX Live helvetic package, and the AMS fonts under the
SIL Open Font License. See the font notices in the TeX distribution.
