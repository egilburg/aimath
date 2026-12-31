A finite maximal prefix code whose group has no full cycle
Revision r1 · 31 December 2026
https://github.com/egilburg/aimath/tree/full_cycles_in_prefix_codes-r1/full_cycles_in_prefix_codes

The answer to Dominique Perrin’s question is negative even for finite
maximal binary prefix codes. For bifix codes the answer is affirmative.
The report explains what the suffix condition prevents and why changing
one interchange in the construction restores a full cycle.

Read full_cycles_in_prefix_codes.pdf. Pages 1–4 prove the main result.
Page 5 compares the sizes. Pages 6–8 establish sharp bounds within the
specified decoder family. The minima over all prefix codes remain open.

Using the automata
------------------
Download automata.zip for both tables, a standalone checker, expected
output, instructions and license. This convenience copy was added on
31 December 2026 after the r1 tag. The PDF and tables are unchanged.

The two CSV files encode the minimal complete deterministic automata for
X*, the set of all concatenations of codewords, including the empty word.
State 0 is both the initial state and the only accepting state. Row i
lists the next state on a and on b. To read one codeword, start at 0
and stop at the first nonempty return to 0. For example, in either table
abbabaab and aaabbabaab are both codewords.

File               Rule in Section 3     States     Words     Max length
automata/H.csv     previous token          58      471,790       28
automata/S.csv     incoming token          50      549,550       32

Reproduction
------------
With Python 3.11 or later and assertions enabled, run from this folder.

  (cd automata && python3 ../check_tables.py)
  mkdir replay
  (cd replay && python3 ../verify.py)
  cmp automata/H.csv replay/H.csv
  cmp automata/S.csv replay/S.csv

The first command reads the supplied tables. The second script generates
fresh tables. Both scripts use only the standard library. Compare their
outputs with verification/check_tables.txt and verification/verify.txt.
Use a fresh directory for each run. See verification/CLAIM_MAP.txt for
the hypotheses, checks and limits, and verification/PROVENANCE.json
for the recorded results. Written proof with adversarial AI review and
finite computational checks. No expert review or formal proof is claimed.

Build the PDF with pdfLaTeX and latexmk.

  sh build_report.sh 1798675200 full_cycles_in_prefix_codes.tex

The output is build/full_cycles_in_prefix_codes.pdf. The references are
in the TeX source. To verify the supplied files on a system with GNU
coreutils, run sha256sum -c SHA256SUMS before rebuilding.

Citation, license and corrections
---------------------------------
Use citation.bib for this edition. The report and accompanying original
materials are available under CC BY 4.0. See LICENSE.txt. The cited book
is not distributed. Python and TeX are supplied separately under their
own licenses. Their distributions contain the applicable notices.
See CORRECTIONS.txt to report an error.
