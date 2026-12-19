Abstract freeness, finite presentability, and growth in free associative algebras

Revision r4, released 2026-12-19.
Current edition: https://github.com/egilburg/aimath/tree/undecidability_of_abstract_freeness_on_two_letters-r4/abstract_freeness/undecidability_of_abstract_freeness_on_two_letters
Earlier public edition r2: https://github.com/egilburg/aimath/tree/undecidability_of_abstract_freeness_on_two_letters-r2/abstract_freeness/undecidability_of_abstract_freeness_on_two_letters

This attribution revision credits the earlier Cordero-supervised unrestricted binary result and unweighted graph criterion. It identifies the homogeneous theorem and the other refinements in this report.
Earlier result: https://github.com/ChristopheSeverin/Formal-verification-of-the-theory-of-codes/pull/2

The review follow-up tightens the scope comparison and prints the pinned
earlier reference (merge commit 29298d7). Theorem 1(1) now states
homogeneous binary undecidability. The report is 18 pages.
The PDF links to the claim map archived with this edition.

GPT 6.3 Astra independently reviewed the written mathematics on 2026-12-12 UTC and reported no blocking gaps within the stated claims. The review used the written arguments and standard external results, with no independent literature audit. Human expert review is unrecorded.

The report gives decision boundaries by alphabet size, polynomial degree
and coefficient field. It determines the binary quadratic case, gives
exact minimal presentations and Hilbert series for specified rewrite
and one-marker families, and proves Sigma^0_2-completeness of finite
presentability and of rationality and algebraicity of Hilbert series
for homogeneous input lists in the stated regimes.

Read undecidability_of_abstract_freeness_on_two_letters.pdf. The editable TeX source is undecidability_of_abstract_freeness_on_two_letters.tex.
Build the report with ./build_report.sh using latexmk, XeLaTeX and Latin Modern fonts.

Lean entrypoint: lean/DecidingAbstractFreenessFull.lean
See verification/CLAIM_MAP.txt for declarations and coverage,
verification/PROVENANCE.json for exact check inputs and results,
and verification/REVIEW.txt for written-proof review status.
Use Elan and the compiler and dependency pins in lean/lean-toolchain
and lean/lake-manifest.json. Reproduction commands:

  cd lean
  LAKE_ARTIFACT_CACHE=false lake build DecidingAbstractFreenessFull
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true StatementCheck.lean

Report and supporting material: CC BY 4.0 (LICENSE.txt).
Lean and Mathlib are separately fetched under their recorded licenses.
See THIRD_PARTY_NOTICES.txt and CORRECTIONS.txt.
