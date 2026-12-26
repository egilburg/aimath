# Port and verification record

This document records the migration of the standalone `r6` Lean 4.33.1 supplement
for *The Complexity of Finite Maximal Code Inclusion*
(source commit `dfd0fc2c14b516bda4af0dd3118ad709baee81ad`, path
`complexity_of_finite_maximal_code_inclusion/lean`) to the shared Public Lean /
Palomar `v4.37.1` format.

## Toolchain and dependency pins

- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- Transitive Lake dependencies: pinned identically in `lake-manifest.json` with
  package name `ComplexityFMCInclusionPalomar` matching `lakefile.toml`.

## Key migration adjustments (`v4.33.1` → `v4.37.1` + Palomar module format)

1. **Per-file 10,000-line Palomar source cap (both >10k-line `r6` files resolved):**
   - `ComplexityFMCInclusion/TM2Algorithms.lean` (11,436 lines in `r6`) was split
     cleanly at `end TargetHelpers` into `ComplexityFMCInclusion/TM2AlgorithmsBase.lean`
     (4,990 lines) and `ComplexityFMCInclusion/TM2Algorithms.lean` (6,485 lines).
   - `BoundedCodeFactors/PolyTime.lean` (11,248 lines in `r6`) was replaced by the
     modularized `BoundedCodeFactors/TM2Compiler.lean` (907 lines, from `bounded_rational_code_factors`
     at commit `4d4161c53b552df428679f9e9607c2264335b52b`), dropping the unused
     `BoundedCodeFactors/Counterexample.lean` (5,448 lines) and `BinaryTransfer/Stability.lean`
     (301 lines). Only the minimal `BinaryNonfreeFactorization/Binary.lean` (`AB` and
     `Fintype AB`) is retained alongside the 11 ported prerequisite modules.
   - Maximum source file across all 51 `.lean` files is 6,485 lines (`TM2Algorithms.lean`),
     well within the 10,000-line hard limit.
2. **Lean `v4.37.1` module system and visibility:**
   - Added `module`, `public import`, `@[expose] public section`, and
     `set_option autoImplicit false` across all 51 `.lean` files (`Challenge.lean`,
     `Solution.lean`, `Audit.lean`, `ComplexityFMCInclusion.lean`, and the 47 modules
     under `BinaryNonfreeFactorization/`, `BoundedCodeFactors/`,
     `ReutenauerFactorization/`, and `ComplexityFMCInclusion/` including all 16
     `LocalCertShards/`).
   - Promoted helper declarations referenced in `@[expose] public def` bodies out of
     `private` while keeping cross-file colliding private helpers scoped.
3. **Lean `v4.37.1` / Mathlib API & linter updates (0 warnings outside `Challenge.lean`):**
   - Updated deprecated lemmas (`if_pos`/`if_neg`/`dif_pos`/`dif_neg`, `cond_true`/`cond_false`,
     `Polynomial.coeff_one_zero`, `Polynomial.ext_iff`) and Mathlib `v4.37.1` changes
     (factored `isDeadQ` in `LocalCertFast.lean`, replaced removed `Option.instBEq`
     in `UnboundedCore.lean`, fixed `Fin (A' + 1)` vs `Fin A_size` conversion in
     `TM2Algorithms.lean`, increased `maxHeartbeats` where needed in `Order30Core.lean`
     and `TM2Algorithms.lean`, and cleared all 82 linter warnings).
4. **Comparator interface (`Challenge.lean`, `Solution.lean`, `comparator.json`, `Audit.lean`):**
   - Created Mathlib-only `Challenge.lean` (733 lines, 34,530 bytes, tactic-free
     definitions, 19 deliberate theorem `sorry`s covering PDF Lemma 3 + pins, Theorem 1
     all four variants + length-30 input bound + quartic size bound and maximum length at most 61 +
     superalphabet exclusion, PDF Lemma 4 degrees + low-slice locking, Theorem 2 all four
     variants + duplicate-singleton distinct-word guards, and unconditional `FinTM2`
     Cook–Levin `nae3sat_npComplete` and `graph3Colorable_npComplete`).
   - Created `Solution.lean` (byte-identical vocabulary definitions from `Challenge.lean`
     plus private bridges to `ComplexityFMCInclusion`, proving all 19 endpoints) and
     `comparator.json` (`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`).
   - Extended `Audit.lean` with `module` header and all 19 `ComplexityFMCInclusionPalomar`
     Comparator endpoint checks alongside all 55 original `r6` `Audit.lean` checks
     (74 transitive axiom checks total).

## Verification results (2026-12-26)

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` from clean `.lake/build`:
  PASS (2,865 jobs, 19 intentional theorem `sorry`s only).
- `LAKE_ARTIFACT_CACHE=false lake build` from clean `.lake/build`:
  PASS (6,902 jobs, 0 errors, 0 warnings outside `Challenge.lean`).
- `lake env lean -DwarningAsError=true Audit.lean`:
  PASS (exit 0, 74 transitive axiom checks, each using only
  `{propext, Classical.choice, Quot.sound}`, 0 disallowed).
- `lake comparator --paranoid` (bubblewrap sandbox, total wall time 7,255s):
  PASS (`Your solution is okay!`) across all 6 independent kernels:
  - Lean paranoid kernel: accepts
  - `lean4lean` kernel: accepts (50,783 declarations)
  - `nanoda` kernel: accepts
  - `con-leche` kernel: accepts (50,786 declarations, parse 7.9s, check 601.1s, peak RSS 5.43 GiB)
  - `con-ron` kernel: accepts (50,786 declarations)
  - Lean default kernel: accepts
- Upstream `PalomarSubmission` validators (`c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`):
  - `source_requirements.inspect_lean_sources`: PASS (51 files checked, 0 errors;
    max source file 6,485 lines in `ComplexityFMCInclusion/TM2Algorithms.lean`).
  - `submission_contract.load_formalization_metadata`: PASS (`v0.4`, 19 statements).
  - `submission_contract.normalized_provenance`: PASS (`source-based`, `substantive-development`).
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `dbg_trace`, `extern`, `csimp`) outside `Challenge.lean` and
  private-ref scan: 0 hits.
- Independent read-back review against `r6` manuscript & `PUBLIC_LEAN_FORMAT.md`:
  PASS across all 19 Comparator statements and all vocabulary definitions; the
  three documentation items flagged before writing this record (missing
  `verification/PORT.md`, `Eq. (9)` → `Eq. (11)` for `\label{eq:degrees}`, and
  rendered PDF Section 3 / Section 6 numbering) were corrected and re-verified.
