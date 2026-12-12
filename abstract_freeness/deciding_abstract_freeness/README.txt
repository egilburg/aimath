Deciding abstract freeness in free associative algebras

Revision r2, published 2026-12-12.
Archived edition: https://github.com/egilburg/aimath/tree/deciding_abstract_freeness-r2/abstract_freeness/deciding_abstract_freeness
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
