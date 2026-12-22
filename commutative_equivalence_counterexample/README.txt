A counterexample to the commutative equivalence conjecture
Revision r2 · 22 December 2026
Source: https://github.com/egilburg/aimath
https://github.com/egilburg/aimath/tree/commutative_equivalence_counterexample-r2/commutative_equivalence_counterexample

Every word may be rearranged independently. Even with this freedom,
a finite maximal code need not have a prefix representative. The
five-page report gives an explicit binary counterexample and a proof
that can be checked by hand. No minimality or priority claim is made.

This revision adds the complete factorization of the commutative
quotient for the same 307 words. Section 6 applies Corollary 14.5.3
of Codes and Automata and proves that both factors are irreducible.
The original proof and the family of unbounded deficits are retained.
The first edition remains available at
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
For the separate comparison in Section 7, download the original words.txt
from the following source and supply its path as the only argument.

https://github.com/SatoriYoukai/schutzenberger-counterexample/blob/23a117132fbbf41099a13ebc510beecc0a87f773/words.txt

    python3 verify.py /path/to/words.txt > codewords.txt

See verification/CLAIM_MAP.txt for the exact checks and their limits,
and verification/PROVENANCE.json for dates, review and build details.
This AI-generated report has had LLM review. No human expert review
is recorded. The finite checks do not formalize the proof in Lean.

For citation, use the title, revision, date and edition link above
or citation.bib. See CORRECTIONS.txt to report an issue.
CC BY 4.0 covers the original package material. See LICENSE.txt.
The cited literature and external word list remain with their respective
rightsholders. Python and TeX Live are external tools. Their distributions
supply their licenses and notices. The PDF uses Latin Modern fonts
under the GUST Font License (https://www.gust.org.pl/projects/e-foundry/licenses).
