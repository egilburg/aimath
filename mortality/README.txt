Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids
Report revision 2026-12-25-r5 (25 December 2026).

Read exponential_mortality_bound_for_finite_real_matrix_monoids.pdf or its
editable TeX source. Build the report with bash build_report.sh.

For a finite entire real matrix monoid in dimension n with minimum rank s,
a word attains s within B(n,s) = n*2^(n-s) - n(n+1)/2 + s(s-1)/2 letters.
At s = 0 this improves r2 from order n^2*2^n to n*2^n. Edition r3 introduced
the sharp planar threshold four, invariant-flag bounds and exact independent
small blocks, a boundedness/individual-periodicity boundary, and cubic-size
valid compressed witness existence with evaluator correctness. Edition r4
updated presentation and disclosure only.

Edition r5 carries over the mathematical statements, proofs and examples
of r4. It updates the Lean software citation, disclosure template and PDF
build script, and replaces the bundled Lean 4.33.1 supplement with links to
the standalone Lean 4.37.1 proof project at commit
cc8bc2acb329984d563a93e91ade985a69b3c936:
https://github.com/egilburg/aimath/tree/cc8bc2acb329984d563a93e91ade985a69b3c936/mortality

The standalone Lean 4.37.1 project contains 25 focused mathematical modules,
exposes 18 compared statements through Challenge.lean / Solution.lean /
comparator.json, passes Audit.lean (-DwarningAsError=true, 46 transitive axiom
checks strictly in {propext, Classical.choice, Quot.sound}), and passes
sandboxed lake comparator --paranoid across all six independent kernels.
Verification summaries are in verification/BUILD_AND_AUDITS.txt,
verification/CLAIM_MAP.txt, verification/DECLARATIONS.txt, and
verification/PROVENANCE.json.

The report does not claim mathematical authorship, academic credit,
subject-matter expertise, peer review, or independent expert validation.
Edition alias mortality-r5 identifies this edition; earlier tags remain fixed.

Almeida-Steinberg's flag method and the classical Cerny example are credited.
No global priority or unmatched best-known assertion is made. Read the report's
exact comparisons.

License: LICENSE.txt (CC-BY-4.0 for rights that can be granted).
Third-party notices: THIRD_PARTY_NOTICES.txt.
Citation: citation.bib. Changes: CHANGES.txt. Corrections: CORRECTIONS.txt.
Source: https://github.com/egilburg/aimath

Archived edition
https://github.com/egilburg/aimath/tree/mortality-r5/mortality
