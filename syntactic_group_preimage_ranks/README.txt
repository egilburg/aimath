Preimage ranks of syntactic groups: A counterexample and a sharp bound for finite prefix codes
Revision r1 · 26 December 2026 · 4 pages
Source: github.com/egilburg/aimath
https://github.com/egilburg/aimath/tree/syntactic_group_preimage_ranks-r1/syntactic_group_preimage_ranks

Read syntactic_group_preimage_ranks.pdf for the proofs and references.
The report disproves the rank conjecture stated by Perrin and Rindone in
On syntactic groups (2003), equation (1). For a nonempty finite prefix code
X of size n, a maximal subgroup H of degree d > 0 in the syntactic monoid of
X*, and any subgroup G <= H, the free rank r_G of K_G = <phi^{-1}(G)> <= F(A)
satisfies r_G - 1 <= [H : G] * C(n - 1, d) <= [S_d : G] * C(n - 1, d).
A five-word binary bifix code gives d = 3, H = S_3, and r_H = 3 (4 < 6).
Five words are minimal when G = H is itself a noncyclic maximal subgroup.
A single binary bifix code X_{n-1} attains equality simultaneously for every 1 <= d < n
and every G <= S_d (including X_4 with d = 3 and r_H = 5). Boundary cases
m = d = 1 and d > m >= 0 are also included.

Verification and standalone Lean 4.37.1 proof
Read verification/CLAIM_MAP.txt for the scope and proof locations and
verification/PROVENANCE.json for dated checks and hashes. Revision r1 links
the standalone Lean 4.37.1 / Palomar formalization on the lean branch:
  Standalone Lean proof: https://github.com/egilburg/aimath/tree/401fd10466ba94045a21e1b87850ec7182e8fa2d/syntactic_group_preimage_ranks
  Lean claim map:        https://github.com/egilburg/aimath/blob/76b5acd213c81fdbe35384dd6541846d6ab2e5c2/syntactic_group_preimage_ranks/verification/CLAIM_MAP.md
  Comparator config:     syntactic_group_preimage_ranks/comparator.json (8 targets)

All 8 Comparator targets in SyntacticGroupPreimageRanksPalomar and 25 supporting
internal lemmas (33 transitive axiom checks in Audit.lean) pass with standard
Lean axioms {propext, Classical.choice, Quot.sound}. All six kernels accepted
the 8 targets in the sandboxed `lake comparator --paranoid` run. This AI-generated
report has written proofs, AI review, and Lean machine verification of the
encoded theorems. No independent human expert review was reported.
See Section 1 for the disclosure and CORRECTIONS.txt to report an error.

Rebuild from this directory
Use TeX Live with pdfLaTeX, Latin Modern, PSNFSS fonts, and TikZ.
Keep disclosure.tex beside the main TeX file. The bibliography is inline.
Check the supplied files, then build into an empty build directory (two passes).

  sha256sum -c SHA256SUMS
  mkdir -p build
  TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build syntactic_group_preimage_ranks.tex
  TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build syntactic_group_preimage_ranks.tex
  cmp syntactic_group_preimage_ranks.pdf build/syntactic_group_preimage_ranks.pdf

Other TeX or font versions may change the PDF bytes. PUBLICATION.json
lists the payload. SHA256SUMS also covers PUBLICATION.json and omits itself.

Citation and license
Cite the title, revision, date and archive URL above. See citation.bib.
The contributed material is available under CC BY 4.0 (LICENSE.txt).
Give the source credit, link the license and identify changes.
The cited works retain their own rights. The book and articles are cited only.
TeX Live, its packages and fonts retain their upstream licenses. See the TeX Live
distribution and package manuals for notices. The PDF embeds font subsets.
Latin Modern is distributed under the GUST Font License, Nimbus Sans L
(© 1999 URW++ Design & Development) under the terms of the TeX Live helvetic
package, and the AMS fonts under the SIL Open Font License. See the font
notices in the TeX distribution.
