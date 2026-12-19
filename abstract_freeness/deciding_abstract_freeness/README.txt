Recognizing abstractly free subalgebras

Revision r4, released 2026-12-19.
Current edition: https://github.com/egilburg/aimath/tree/deciding_abstract_freeness-r4/abstract_freeness/deciding_abstract_freeness
Earlier public edition r2: https://github.com/egilburg/aimath/tree/deciding_abstract_freeness-r2/abstract_freeness/deciding_abstract_freeness

This attribution revision credits the earlier Cordero-supervised unrestricted binary result and unweighted graph criterion. It identifies the homogeneous theorem and the other refinements in this report.
Earlier result: https://github.com/ChristopheSeverin/Formal-verification-of-the-theory-of-codes/pull/2

The review follow-up tightens the scope comparison and prints the pinned
earlier reference (merge commit 29298d7). The short theorem retains its
homogeneous hypothesis in the undecidability statement.
The PDF links to the claim map archived with this edition.

GPT 6.3 Astra independently reviewed the written mathematics on 2026-12-12 UTC and reported no blocking gaps within the stated claims. The review used the written arguments and standard external results, with no independent literature audit. Human expert review is unrecorded.

For every fixed effective field and finite nonempty alphabet, abstract
freeness is decidable on one letter and undecidable on two or more letters,
even for homogeneous inputs. This holds for both algebra and unital ring
isomorphism. The proof includes the finite-tape Post correspondence
reduction, transition table and unary decision procedure.

Read deciding_abstract_freeness_in_free_associative_algebras.pdf. The editable TeX source is deciding_abstract_freeness_in_free_associative_algebras.tex.
Build the report with ./build_report.sh using latexmk, XeLaTeX and Latin Modern fonts.

Lean entrypoint: lean/DecidingAbstractFreeness.lean
See verification/CLAIM_MAP.txt for declarations and coverage,
verification/PROVENANCE.json for exact check inputs and results,
and verification/REVIEW.txt for written-proof review status.
Use Elan and the compiler and dependency pins in lean/lean-toolchain
and lean/lake-manifest.json. Reproduction commands:

  cd lean
  LAKE_ARTIFACT_CACHE=false lake build DecidingAbstractFreeness
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true StatementCheck.lean

Report and supporting material: CC BY 4.0 (LICENSE.txt).
Lean and Mathlib are separately fetched under their recorded licenses.
See THIRD_PARTY_NOTICES.txt and CORRECTIONS.txt.
