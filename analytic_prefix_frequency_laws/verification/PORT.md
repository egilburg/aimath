# Port and verification record

This document records the migration of the standalone `r2` Lean 4.33.1 supplement
for *Analytic laws for recognizable prefix frequencies* (public edition commit
`eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81`, path
`analytic_prefix_frequency_laws/lean`, plus `SourceInitialGapWeights.lean` from
the original Lean 4.33.1 development commit
`73edf1d96438cde89dbac16c70106003b35d2f06`) to the shared Public Lean / Palomar
`v4.37.1` format.

## Toolchain and dependency pins

- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- Transitive Lake dependencies: pinned identically in `lake-manifest.json` with
  package name `AnalyticPrefixFrequencyLawsPalomar` matching `lakefile.toml`.

## Key migration adjustments (`v4.33.1` → `v4.37.1` + Palomar module format)

1. Added `SierpinskiFormal/SourceInitialGapWeights.lean` (verified byte-identical
   to the original Lean 4.33.1 formal source commit
   `73edf1d96438cde89dbac16c70106003b35d2f06`) alongside the 270 modules from the
   `r2` standalone closure, plus root `SierpinskiFormal.lean` importing
   `SierpinskiFormal.SourceInitialGapWeights` and
   `SierpinskiFormal.ModuleOneMarkerAtomicLaw` (271 library modules + root +
   `Challenge.lean` + `Solution.lean` + `Audit.lean` = 275 tracked `.lean` files).
2. Converted all 275 `.lean` files to Lean 4's module system (`module`,
   `public import`, `@[expose] public section`, and
   `set_option autoImplicit false`). Every file stays well below the 10,000-line
   cap (maximum 883 lines in `Solution.lean`).
3. Updated Lean `v4.37.1` / Mathlib imports and APIs across `SierpinskiFormal/`:
   - Updated moved/removed imports (`Mathlib.Analysis.NormedSpace.FunctionSeries`
     → `Mathlib.Analysis.Normed.Group.FunctionSeries`, removed core
     `Mathlib.Data.List.SplitOn`, split `Mathlib.MeasureTheory.Measure.Dirac`
     into `Dirac.Def` + `Dirac.Basic`, and updated `Mathlib.Data.Fintype.Units`
     → `Mathlib.Algebra.GroupWithZero.Units.Fintype`).
   - Adapted API renames and signature updates (`FiniteField.expand_card` →
     `FiniteField.Polynomial.expand_card`, `Nat.strong_induction_on` `ind`
     branch, `EMetric.ball` → `Metric.eball`, `NormedSpace.eq_iff_forall_dual_eq`
     → `SeparatingDual.eq_iff_forall_dual_eq`, `WeakDual.eval_continuous` →
     `WeakDual.continuous_eval`, `WeakBilin.eval_continuous` / `isEmbedding` /
     `tendsto_iff_forall_eval_tendsto` → `LinearMap.IsWeak.*` with
     `WeakBilin.pairing`, `Measurable.ennreal_tsum` → `Measurable.tsum`,
     `Measure.map_dirac` → `Measure.map_dirac'`, `eLpNorm_one_eq_lintegral_eNorm`,
     `tendsto_finsetSum` / `integral_finsetSum`, `uniformIntegrable_of`,
     `Matrix.rank_eq_finrank_range_toLin`, `summable_of_hasFiniteSupport`,
     `Measurable.of_eval`, `Polynomial` `coeff` constructor).
   - Resolved all deprecation, `letI`/`haveI`, unused `simp` argument, unused
     variable, and `unusedSectionVars` (`omit [...] in`) warnings across all 271
     library modules to achieve **0 warnings outside `Challenge.lean`**.
4. Created Mathlib-only `Challenge.lean` (431 lines, 21,707 bytes — well within
   the 1,000-line / 100 KiB cap; zero tactic proofs inside definitions,
   structures, or instances) stating all **11 compared theorems** in
   `namespace AnalyticPrefixFrequencyLawsPalomar` covering Theorem 3.1
   (clauses 1–5, Equations (1)–(6) and (12)), Equation (4) initial-gap weights,
   the joint vector law, and Section 6.2's exact selector-to-source coupling.
   Built matching `Solution.lean` (character-identical vocabulary block plus
   explicit bridges to `SierpinskiFormal`) and `comparator.json` listing all 11
   endpoints with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.
5. Built `Audit.lean` (`module` header) checking all 11
   `AnalyticPrefixFrequencyLawsPalomar` Comparator endpoints alongside all 17
   original `r2` `SierpinskiFormal` audited declarations (28 transitive axiom
   checks total).
6. Aligned all section, theorem, and equation references in `Challenge.lean`,
   `Solution.lean`, `README.md`, `formalization.yaml`, and
   `verification/CLAIM_MAP.md` with the rendered PDF numbering (Section 1 =
   disclosure, Sections 2–9 = mathematical exposition and formal correspondence).

## Verification results (2026-12-26)

- **Independent Challenge build**: `rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build Challenge`
  PASS (6,337 jobs, 0 errors, 11 intentional theorem `sorry`s only).
- **Clean full build**: `rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build`
  PASS (7,835 jobs, 0 errors, **0 warnings** outside `Challenge.lean`).
- **Strict axiom and type audit**: `lake env lean -DwarningAsError=true Audit.lean`
  PASS (exit 0, 28 transitive axiom checks — 11 Comparator endpoints + 17 original
  library declarations — all strictly subsets of
  `{propext, Classical.choice, Quot.sound}`, 0 disallowed axioms).
- **Sandboxed 6-kernel Comparator check**: `lake comparator --paranoid` (Linux
  `bubblewrap` sandbox, 564s wall time):
  PASS (`Your solution is okay!`) across all 6 independent kernels:
  - Lean paranoid kernel: accepts
  - `lean4lean` kernel: accepts (50,729 declarations)
  - `nanoda` kernel: accepts
  - `con-leche` kernel: accepts (50,732 declarations; parse 4.8s, check 25.8s, peak RSS 0.40 GiB)
  - `con-ron` kernel: accepts (50,732 declarations)
  - Lean default kernel: accepts
- **Upstream `PalomarSubmission` validators**:
  - `source_requirements.inspect_lean_sources`: PASS (275 `.lean` files checked,
    0 errors; `Challenge.lean` 431 lines / 21,707 bytes; max source file 883 lines).
  - `submission_contract.load_formalization_metadata`: PASS (`v0.4`).
  - `submission_contract.normalized_provenance`: PASS (`source-based`,
    `substantive-development`).
- **Hygiene and integrity checks**:
  - Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
    `implemented_by`, `dbg_trace`, `extern`, `csimp`) outside `Challenge.lean`: 0 hits.
  - Private-reference scan: 0 hits.
  - SHA-256 checksums for all tracked project files recorded in
    [PROOF_SHA256SUMS](PROOF_SHA256SUMS) and verified via `sha256sum -c`.
- **Independent read-back review** against the `r2` manuscript, `CLAIM_MAP.txt`,
  `ReportProof.lean`, and repository Public Lean format rules: PASS after adding
  this `PORT.md` and applying 2 minor metadata polish edits in `formalization.yaml`
  (aligning the Conant citation note to Corollary 4.15 and removing a brittle
  source line count).
