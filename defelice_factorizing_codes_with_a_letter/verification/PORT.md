# Port and verification record

This document records the migration of the standalone `r5` Lean 4.33.1 supplement
for *A Counterexample to De Felice's Problem on Factorizing Codes*
(source commit `b8997bed4405d345560e0d44026f3a4bdf360f6d`, path
`defelice_factorizing_codes_with_a_letter/lean`) to the shared Public Lean /
Palomar `v4.37.1` format.

## Toolchain and dependency pins

- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- Transitive Lake dependencies: pinned identically in `lake-manifest.json` with
  package name `DeFeliceLetterCodePalomar` matching `lakefile.toml`.

## Key migration adjustments (`v4.33.1` → `v4.37.1` + Palomar module format)

1. Added `module`, `public import`, `@[expose] public section`, and
   `set_option autoImplicit false` across all 21 `.lean` files (`Challenge.lean`,
   `Solution.lean`, `Audit.lean`, `DeFeliceLetterCode.lean`, and the 17 modules
   under `BinaryNonfreeFactorization/`, `BoundedCodeFactors/`,
   `ReutenauerFactorization/`, and `DeFeliceLetterCode/`).
2. Added `public import Mathlib.Data.List.ReduceOption` in
   `BinaryNonfreeFactorization/Defs.lean`, updated strong-induction branch names
   (`h` → `ind`) in `ReutenauerFactorization/PolyDivision.lean`, removed one
   redundant tactic after `rw` in `ReutenauerFactorization/Corollaries.lean`,
   and added an explicit `Q.Finite` type annotation in
   `DeFeliceLetterCode/TwoTermFactor.lean`.
3. Updated Lean `v4.37.1` / Mathlib deprecations across the 18 library modules
   (`if_pos`/`if_neg`/`dif_pos`/`dif_neg`, `Set.mem_setOf_eq`, `push_neg`,
   `ENNReal.tsum_*` / `ENNReal.summable`, `Matrix.toLin'_mul` → `Matrix.mulVecLin_mul`,
   `pow_le_one'`, `Finset.prod_le_one'`, deprecated `Mathlib.Data.{Complex,ENNReal}`
   imports, unused section variables and `letI` lints) to achieve 0 warnings
   outside `Challenge.lean`.
4. Cleaned stale draft filenames and pre-disclosure section numbers in doc
   comments across `DeFeliceLetterCode/` to match the rendered PDF section
   numbering (Section 1 = disclosure, Sections 2–5 = mathematical content).
5. Created Mathlib-only `Challenge.lean` (284 lines, 13,588 bytes, 9 deliberate
   theorem `sorry`s), `Solution.lean` (byte-identical vocabulary definitions
   plus short bridges to `DeFeliceLetterCode`), and `comparator.json` listing
   all 9 headline endpoints and `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.
6. Extended `Audit.lean` with `module` header and all 9
   `DeFeliceLetterCodePalomar` Comparator endpoint checks alongside the 55
   original `r5` checks (64 transitive axiom checks total).

## Verification results (2026-12-25)

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` from clean `.lake/build`:
  PASS (2,007 jobs, 9 intentional theorem `sorry`s only).
- `LAKE_ARTIFACT_CACHE=false lake build` from clean `.lake/build`:
  PASS (4,102 jobs, 0 errors, 0 warnings outside `Challenge.lean`).
- `lake env lean -DwarningAsError=true Audit.lean`:
  PASS (exit 0, 64 transitive axiom checks, all strictly subsets of
  `{propext, Classical.choice, Quot.sound}`, 0 disallowed).
- `lake comparator --paranoid` (bubblewrap sandbox):
  PASS (`Your solution is okay!`) across all 6 independent kernels:
  - Lean paranoid kernel: accepts
  - `lean4lean` kernel: accepts (24,385 declarations)
  - `nanoda` kernel: accepts
  - `con-leche` kernel: accepts (24,388 declarations, 11.3s check, peak RSS 0.23 GiB)
  - `con-ron` kernel: accepts (24,388 declarations)
  - Lean default kernel: accepts
- Upstream `PalomarSubmission` validators (`c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`):
  - `source_requirements.inspect_lean_sources`: PASS (21 files checked, 0 errors;
    max source file 2,921 lines in `DeFeliceLetterCode/Defs.lean`).
  - `submission_contract.load_formalization_metadata`: PASS (`v0.4`).
  - `submission_contract.normalized_provenance`: PASS (`source-based`, `substantive-development`).
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `extern`) outside `Challenge.lean` and private-ref scan: 0 hits.
- Independent read-back review: PASS (0 mathematical, section-numbering,
  metadata, or leakage defects across all 25 definitions and all 9 compared
  statements; the missing `verification/PORT.md` flagged prior to writing this
  record is now resolved).
