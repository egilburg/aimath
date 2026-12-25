A counterexample to the commutative equivalence conjecture
Revision r3 · 25 December 2026
Source: https://github.com/egilburg/aimath
https://github.com/egilburg/aimath/tree/commutative_equivalence_counterexample-r3/commutative_equivalence_counterexample

Every word may be rearranged independently. Even with this freedom,
a finite maximal code need not have a prefix representative. The
report gives an explicit binary counterexample with 307 words.
It makes no minimality or priority claim.

Revision r3 connects the written proof to a standalone Lean 4.37.1
formalization. It adds a direct synchronization test, makes the
nonassociation of the factors explicit and gives the exact negative
coefficients for every member of the amplified family. The formal
statements were developed against r2. The underlying example and
the answers to the two questions are unchanged.

Standalone proof and reproduction commands
https://github.com/egilburg/aimath/tree/7728acbdecb16ac9e98afe4f18b38822e0401f46/commutative_equivalence_counterexample
Exact statement map
https://github.com/egilburg/aimath/blob/7728acbdecb16ac9e98afe4f18b38822e0401f46/commutative_equivalence_counterexample/verification/CLAIM_MAP.md
Verified inputs
https://github.com/egilburg/aimath/blob/7728acbdecb16ac9e98afe4f18b38822e0401f46/commutative_equivalence_counterexample/verification/PROOF_SHA256SUMS

Theorems 1 and 2, Corollary 3 and the additional claims in the map
are proved in Lean. The two statement and solution modules serve
different purposes. Only the ten declarations in Challenge.lean
contain placeholders. Solution.lean proves all ten. See the accompanying
verification/CLAIM_MAP.txt for the finite calculations and their limits.

Earlier editions
https://github.com/egilburg/aimath/tree/commutative_equivalence_counterexample-r2/commutative_equivalence_counterexample
https://github.com/egilburg/aimath/tree/commutative_equivalence_counterexample-r1/commutative_equivalence_counterexample

Read a_counterexample_to_the_commutative_equivalence_conjecture.pdf.
The .tex file contains the bibliography and uses disclosure.tex.
To rebuild in this directory, run the following with a POSIX shell
and a full TeX Live installation with pdfLaTeX and Latin Modern.

    sh build_report.sh

pdfTeX can assign a different file identifier on each build.
To check the distributed files before rebuilding, use

    sha256sum -c SHA256SUMS

The optional checker reads the tables directly from the TeX file.
Use Python 3.10 or later, standard library only, with assertions enabled.

    python3 verify.py > codewords.txt

The output is the 307 words, one per line, in lexicographic order.
Its SHA-256 is 4d8bcbed543661d0f1769c0b460cc31308e3e050ee608135fdf528b7743ceabd.
For the separate comparison in Section 8, download the original words.txt
from the following source and supply its path as the only argument.

https://github.com/SatoriYoukai/schutzenberger-counterexample/blob/23a117132fbbf41099a13ebc510beecc0a87f773/words.txt

    python3 verify.py /path/to/words.txt > codewords.txt

See verification/CLAIM_MAP.txt for the exact checks and their limits,
and verification/PROVENANCE.json for dates, review and build details.
This AI-generated report has had LLM review. No human expert review
is recorded. The formal proof is distributed separately at the link above.

For citation, use the title, revision, date and edition link above
or citation.bib. See CORRECTIONS.txt to report an issue.
CC BY 4.0 covers the original package material. See LICENSE.txt.
The cited literature and external word list remain with their respective
rightsholders. Python and TeX Live are external tools. Their distributions
supply their licenses and notices. The PDF uses Latin Modern fonts
under the GUST Font License (https://www.gust.org.pl/projects/e-foundry/licenses).
