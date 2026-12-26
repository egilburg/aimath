Groups of codes: Local degree and the Frobenius question
Revision r1 · 26 December 2026 · 8 pages
Source: github.com/egilburg/aimath
https://github.com/egilburg/aimath/tree/groups_of_codes_question_5-r1/groups_of_codes_question_5

Read groups_of_codes_question_5.pdf for the proofs and references.
The report answers Question 5 of Codes and Automata (p. 592). The authors
withdrew 5a after Liu’s counterexample. For 5b, assume that two noncommuting
words map into the H-class of an idempotent. On its fixed points the largest
degree for an n-word code is n−1 for n ≥ 1 and zero for the empty code.
For 5c, a finite maximal prefix code cannot have a Frobenius group of degree
at least four. The book’s degree-three example attains the boundary.

Verification
Read verification/CLAIM_MAP.txt for the scope and proof locations and
verification/PROVENANCE.json for dated checks and hashes. This AI-generated
report has written proofs and AI review. No expert review was reported.
No formal proof is included.
See Section 1 for the disclosure and CORRECTIONS.txt to report an error.

Rebuild from this directory
Use TeX Live with pdfLaTeX, latexmk, Latin Modern and the PSNFSS fonts.
Keep disclosure.tex beside the main TeX file. The bibliography is inline.
Check the supplied files, then build into an empty build directory.

  sha256sum -c SHA256SUMS
  mkdir -p build
  TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build groups_of_codes_question_5.tex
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
