Commutatively prefix powers of finite codes
De Luca's three conjectures and the question of Carpi and D'Alessandro
Revision r1 · 25 December 2026
Source: https://github.com/egilburg/aimath

Start with commutatively_prefix_powers_of_finite_codes.pdf.

Can grouping several codewords make their letter counts match those of a
prefix code? De Luca's Conjecture 1 for finite complete codes was already
disproved. The two conjectures into which he split it both fail, for
different reasons. One binary code fails for single words but succeeds
for pairs (Section 7, Conjecture 2). Another fails for every group size
(Sections 8–10, Conjecture 3). The latter also answers the question of
Carpi and D'Alessandro. Sections 3–6 illustrate the same obstruction with
a smaller incomplete code.

Lean verification

The accompanying Lean 4.37.1 project proves Theorems 1–3. In particular,
a single complete binary code has a deficit of two at the indicated
letter counts for every positive exponent. Start with the claim map to trace
the statements to their proofs. This report's verification/CLAIM_MAP.txt
explains which calculations are checked separately.

Proof project and build instructions
https://github.com/egilburg/aimath/tree/756b58aef7edfb6d5d2fd7a2ec0bc7554f40b89e/commutative_prefix_powers

Claim map
https://github.com/egilburg/aimath/blob/756b58aef7edfb6d5d2fd7a2ec0bc7554f40b89e/commutative_prefix_powers/verification/CLAIM_MAP.md

Lean statements and proofs
https://github.com/egilburg/aimath/blob/756b58aef7edfb6d5d2fd7a2ec0bc7554f40b89e/commutative_prefix_powers/Solution.lean

To reproduce the verification, check out the proof commit separately
and follow README.md in the project directory.

    git clone --branch lean https://github.com/egilburg/aimath.git aimath-proofs
    git -C aimath-proofs checkout --detach 756b58aef7edfb6d5d2fd7a2ec0bc7554f40b89e
    cd aimath-proofs/commutative_prefix_powers

Reproduction

From the report directory, run

    sha256sum -c SHA256SUMS
    python3 -B verify.py
    python3 -B verify.py --words > X.txt
    python3 -B verify.py --binary > E.txt
    python3 -B verify.py --complete-ternary > Z.txt
    python3 -B verify.py --complete-binary > W.txt
    sh build_report.sh

Use Python 3.10 or later with assertions enabled. Only the standard
library is needed. The four optional exports list 342, 307, 4,213 and
100,993 words respectively, one per line in lexicographic order.
The checker reconstructs the dictionaries, tests unique decipherability
and recomputes the finite tables. For X, Z and W it also counts prefix
positions at exponents 1 through 5. Sections 6, 9 and 10 prove the
claims for every positive exponent.

The build uses a POSIX shell and pdfLaTeX with Latin Modern, microtype
and the packages in the TeX preamble. It replaces the PDF. The distributed
hashes cover the original files, and other TeX installations may produce
different bytes.

Verification and use

The report received adversarial LLM review and finite computational checks.
No independent human expert review is recorded. See
verification/CLAIM_MAP.txt and verification/PROVENANCE.json for scope.
Use citation.bib for citation. CC BY 4.0 applies to the report and its
accompanying material. See LICENSE.txt and THIRD_PARTY_NOTICES.txt.
Corrections are welcome at https://github.com/egilburg/aimath/issues.
