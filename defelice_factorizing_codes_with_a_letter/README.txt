A Counterexample to De Felice's Problem on Factorizing Codes

Revision r5, 7 December 2026.

For every finite q-letter alphabet with q >= 2, the exact minimum
among positively factorizing counterexamples is 1+12(q-1). Lean
verifies the lower bound for all finite maximal positively
factorizing codes and an attaining witness for every prescribed
letter, in both substitution regimes. The unary case and
uniqueness of the normalized binary witness factors are also verified.

Read defelice_factorizing_codes_with_a_letter.pdf. The editable
source is defelice_factorizing_codes_with_a_letter.tex.
See verification/CLAIM_MAP.txt and verification/PROVENANCE.json.

At the package root, run sh build_report.sh with pdfLaTeX, Latexmk
and Latin Modern. The references are embedded in the TeX source.

With Elan available, run these commands from the lean/ directory:

    LAKE_ARTIFACT_CACHE=false lake build DeFeliceLetterCode
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true StatementCheck.lean

The local import closure is included, with Lean and Mathlib pinned
to 4.33.1. The isolated build completed 1,936 jobs with 18 project
modules. Both strict audits passed. Twelve inherited linter
warnings come from supporting code and factorization modules.
