# Port and verification record

This document records the migration of the standalone `r4` Lean 4.33.1 supplement
for *Recognizing abstractly free subalgebras* (source commit
`2338deb3d32a7c1e2fdc067958a61c13ead26324`, path
`abstract_freeness/deciding_abstract_freeness/lean`) to the shared Public Lean /
Palomar `v4.37.1` format.

## Toolchain and dependency pins

- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- Transitive Lake dependencies: pinned identically in `lake-manifest.json` with
  package name `DecidingAbstractFreenessPalomar` matching `lakefile.toml`.

## Key migration adjustments (`v4.33.1` → `v4.37.1` + Palomar module format)

1. Added `module`, `public import`, `@[expose] public section`, and
   `set_option autoImplicit false` across all 13 `.lean` files (`Challenge.lean`,
   `Solution.lean`, `Audit.lean`, `DecidingAbstractFreeness.lean`, and all 9
   modules under `DecidingAbstractFreeness/`).
2. Exposed helper definitions/lemmas referenced inside public exposed definitions
   and instances (`Defs.lean`, `RewriteCriterion.lean`, `PCPVerifierMachine.lean`,
   `TwelveMarkerPCP.lean`), and added explicit universe/variable binders required
   by `autoImplicit false` (`FreeAlgBasics.lean`, `GaussianElimination.lean`).
3. Added private `import all Mathlib.Basic.Denumerable` and
   `import all Mathlib.Data.Rat.Denumerable` in `DecidingAbstractFreeness/Computability.lean`
   so the internal `ℚ`-encoding proof (`ratDenumerable_ofNat_encode_val`) can
   unfold Mathlib's `no_expose` `Nat.Subtype.denumerable` / `Rat.instDenumerable`
   definition cleanly under Lean 4.37.1's module system.
4. Added `public import Mathlib.RingTheory.TwoSidedIdeal.Kernel` in
   `RewriteCriterion.lean` and updated Lean `v4.37.1` / Mathlib API and
   deprecation changes (`if_pos`/`if_neg`/`dif_pos`/`dif_neg` →
   `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right`,
   `Primrec.subtype_val` → `Primrec.subtypeVal`, `Finsupp.finsetSum_apply` →
   `sum_apply`, `Polynomial.ext` → `ext`, `cond_true`/`cond_false` →
   `Bool.cond_true`/`Bool.cond_false`, `FreeMonoid.toList` injectivity and
   list induction, `AlgEquiv.ofCommutes`, `Subalgebra.equivOfEq`,
   `Nat.strong_induction_on` `ind` branch, and `List.foldr_cons` in
   `computable_list_filter`), achieving 0 warnings outside `Challenge.lean`.
5. Aligned doc comments in `DecidingAbstractFreeness.lean`,
   `DecidingAbstractFreeness/UnaryAlgorithm.lean`, and
   `DecidingAbstractFreeness/TwelveMarkerPCP.lean` with the rendered PDF section
   numbering (Section 1 = disclosure, Sections 2–5 = mathematical content,
   Appendix = 16-row verifier transition table) and report title.
6. Created Mathlib-only `Challenge.lean` (506 lines, 24,275 bytes, 10 deliberate
   theorem `sorry`s, explicit index-bound terms to guarantee identical
   Challenge/Solution elaboration), `Solution.lean` (character-identical
   vocabulary definitions plus explicit bridges to `DecidingAbstractFreeness`),
   and `comparator.json` listing all 10 headline endpoints and
   `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.
7. Extended `Audit.lean` with `module` header and all 10
   `DecidingAbstractFreenessPalomar` Comparator endpoint checks alongside all 40
   original `r4` checks (50 transitive axiom checks total).

## Verification results (2026-12-25)

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` from clean `.lake/build`:
  PASS (2,853 jobs, 10 intentional theorem `sorry`s only).
- `LAKE_ARTIFACT_CACHE=false lake build` from clean `.lake/build`:
  PASS (6,759 jobs, 0 errors, 0 warnings outside `Challenge.lean`).
- `lake env lean -DwarningAsError=true Audit.lean`:
  PASS (exit 0, 50 transitive axiom checks, all strictly subsets of
  `{propext, Classical.choice, Quot.sound}`, 0 disallowed).
- `lake comparator --paranoid` (bubblewrap sandbox):
  PASS (`Your solution is okay!`) across all 6 independent kernels:
  - Lean paranoid kernel: accepts
  - `lean4lean` kernel: accepts (24,794 declarations)
  - `nanoda` kernel: accepts
  - `con-leche` kernel: accepts (24,797 declarations, 14.7s check, peak RSS 0.29 GiB)
  - `con-ron` kernel: accepts (24,797 declarations)
  - Lean default kernel: accepts
- Upstream `PalomarSubmission` validators (`c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`):
  - `source_requirements.inspect_lean_sources`: PASS (13 files checked, 0 errors;
    max source file 4,772 lines in `DecidingAbstractFreeness/UnaryAlgorithm.lean`).
  - `submission_contract.load_formalization_metadata`: PASS (`v0.4`).
  - `submission_contract.normalized_provenance`: PASS (`source-based`, `substantive-development`).
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `dbg_trace`, `extern`, `csimp`) outside `Challenge.lean`
  and private-ref scan: 0 hits.
- Independent read-back review against `r4` `.tex`, `StatementCheck.lean`,
  `Audit.lean`, and `PUBLIC_LEAN_FORMAT.md`: PASS after fixing 3 minor items
  (changing `related_formalizations[1].relationship` to `independent`,
  rephrasing `PR #2` to `pull request 2`, aligning 5 stale section/title doc
  comments in `TwelveMarkerPCP.lean`, and writing this `PORT.md` + `PROOF_SHA256SUMS`).
