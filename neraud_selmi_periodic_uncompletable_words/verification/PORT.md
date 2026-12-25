# Port and verification record

This document records the migration of the standalone `r5` Lean 4.33.1 supplement
for *A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words*
(source commit `93f2bfc4e950cc16ccddf4e331538d1dad30224a`, path
`neraud_selmi_periodic_uncompletable_words/lean`) to the shared Public Lean /
Palomar `v4.37.1` format.

## Toolchain and dependency pins

- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- Transitive Lake dependencies: pinned identically in `lake-manifest.json` with
  package name `NeraudSelmiPeriodicPalomar` matching `lakefile.toml`.

## Key migration adjustments (`v4.33.1` → `v4.37.1` + Palomar module format)

1. Added `module`, `public import`, `@[expose] public section`, and
   `set_option autoImplicit false` across all 12 `.lean` files (`Challenge.lean`,
   `Solution.lean`, `Audit.lean`, `NeraudSelmiPeriodic.lean`, and the 8 modules
   under `NeraudSelmiPeriodic/`).
2. Replaced compile-time `bits "01..."` (`String` / `Char.ofNat`) calls across
   `Challenge.lean`, `Solution.lean`, `Certificate.lean`, `Example.lean`,
   `LinearExcess.lean`, and `Cutoff.lean` with pure `List Bool` literals. This
   removes `Char.instLinearOrderPackage` / `Std.Packages.LinearPreorderOfLEArgs.ord._autoParam`
   ordering sensitivity in `lean4lean` v4.37.1 so all 6 independent kernels accept
   the exported solution cleanly. (An unused `def bits (s : String)` remains in
   `Certificate.lean` from the `r5` source and is unreferenced.)
3. Exposed `CodeDegree.Periodic.longPeriod` (referenced by public
   `excludedPower` in `Certificate.lean`).
4. Updated Lean `v4.37.1` deprecations and tactics (`if_pos`/`if_neg`/`dif_pos`/`dif_neg`,
   `Finset.nonempty_iff_ne_empty` → `Finset.ne_empty_iff_nonempty.mp`, strong-induction
   case label `h` → `ind` in `LinearExcess.lean`, unused binder `_` in `Example.lean`
   and `_hn_pos` in `MinHeight.lean`, and unused simp args in `Cutoff.lean`).
5. Created Mathlib-only `Challenge.lean` (446 lines, 22,291 bytes, 14 deliberate
   theorem `sorry`s), `Solution.lean` (byte-identical vocabulary definitions plus
   short bridges to `NeraudSelmiPeriodic`), and `comparator.json` listing all 14
   headline endpoints and `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.
6. Extended `Audit.lean` with `module` header and all 14
   `NeraudSelmiPeriodicPalomar` Comparator endpoint checks alongside the 134
   original `r5` checks (148 transitive axiom checks total).

## Verification results (2026-12-25)

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` from clean `.lake/build`:
  PASS (1,661 jobs, 14 intentional theorem `sorry`s only).
- `LAKE_ARTIFACT_CACHE=false lake build` from clean `.lake/build`:
  PASS (2,085 jobs, 0 errors, 0 warnings outside `Challenge.lean`).
- `lake env lean -DwarningAsError=true Audit.lean`:
  PASS (exit 0, 148 transitive axiom checks: 138 using subsets of
  `{propext, Classical.choice, Quot.sound}` + 10 zero-axiom; 0 disallowed).
- `lake comparator --paranoid` (bubblewrap sandbox):
  PASS (`Your solution is okay!`) across all 6 independent kernels:
  - Lean paranoid kernel: accepts
  - `lean4lean` kernel: accepts (9,419 declarations; checks `refutationTrees_part1/2/3`,
    `bfsCertTable_valid`, `seedGaps_0_8/9/10a/10b_ok`, `boundaryWalk_iterStep19`,
    `CodeDegree.Periodic.verified`)
  - `nanoda` kernel: accepts
  - `con-leche` kernel: accepts (9,422 declarations, 31.3s check, peak RSS 1.05 GiB)
  - `con-ron` kernel: accepts (9,422 declarations)
  - Lean default kernel: accepts
- Upstream `PalomarSubmission` validators:
  - `source_requirements.inspect_lean_sources`: PASS (12 files checked, 0 errors).
  - `submission_contract.load_formalization_metadata`: PASS (`v0.4`).
  - `submission_contract.normalized_provenance`: PASS (`source-based`, `substantive-development`).
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`) outside `Challenge.lean`: 0 code occurrences.
- Private-reference scan (`vibemath`, `PR #`, `pull/`): 0 occurrences.
- Independent read-back review: 0 blocking findings. Two minor metadata items
  (Chandelkar–Chadha 2026 Lemma 2.5 cyclic-shift averaging attribution marked
  `adapts`, and exact `Nonempty` quantifier wording in `fidelity.divergences`)
  and `Audit.lean`'s module header and count comment were resolved and re-verified.
