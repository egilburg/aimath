Full cycles in the groups of finite maximal codes
Revision r2 · 31 December 2026
https://github.com/egilburg/aimath/tree/full_cycles_in_prefix_codes-r2/full_cycles_in_prefix_codes

A full cycle visits every point of the group action before returning.
Dominique Perrin asked whether every finite maximal code has one and
whether primitivity would suffice. Both questions have a negative
answer even for binary prefix codes. The least possible degree of
failure among all finite maximal codes is six.

Reading the report
------------------
Start with full_cycles_in_prefix_codes.pdf. Pages 1–2 introduce the
group of a code and explain why bifix codes have a full cycle.
Pages 3–5 give three binary examples. Changing the action of a single
word gives the two groups without a six-cycle and a symmetric group
for comparison.

Pages 6–8 prove the lower bound without a prefix assumption. The key
step excludes degree four by comparing two factorizations of the same
cyclic group. The classification of the groups in degree six needs an
additional hypothesis. Pages 8–10 give it for finite maximal prefix
codes and also for codes with a letter of order a prime times the degree.
Pages 10–12 extend the construction to all even degrees other than
powers of two and prove indecomposability.

Start with automata/simple.csv for the alternating group on six points.
The 70 states recognize the star of the code. Just six states form
the image of the whole set under baaaaab. Page 5 compares the action
of aaaaab on that image with its actions in the two other examples.
For the sharp bound on the orders of the letters see alternating10.csv
in the same directory. See automata/README.txt for the numbering and
the degree-twelve case.

Verification and reproduction
-----------------------------
Adversarial LLM review and finite checks are recorded in
verification/PROVENANCE.json. See verification/CLAIM_MAP.txt for scope.
No independent expert review or formal verification is recorded.
The general proofs are independent of the examples. Simultaneous
equality for the two letter orders uses the finite calculation on
page 12. The report includes the entire table for this calculation.

From this directory, with Python 3.11 or later and assertions enabled,
use an empty directory called replay for the generated tables.

  (cd automata && python3 ../check_tables.py)
  python3 verify.py
  mkdir replay
  (cd replay && python3 ../generate.py)
  for f in automata/*.csv; do cmp "$f" "replay/${f##*/}" || exit 1; done

Compare the output of each program with the file of the same stem
in verification/. Only the standard library is needed.

To rebuild with pdfLaTeX and latexmk, run

  sh build_report.sh 1798750200 full_cycles_in_prefix_codes.tex

The output is build/full_cycles_in_prefix_codes.pdf. The bibliography
is in the TeX source. To check the distribution with GNU coreutils,
run sha256sum -c SHA256SUMS before rebuilding.

Citation, license and corrections
---------------------------------
Use citation.bib for this edition. The report and accompanying original
materials are available under CC BY 4.0. See LICENSE.txt. The cited book
is not distributed. Python and TeX are supplied separately under their
own licenses. See CORRECTIONS.txt to report an error.
