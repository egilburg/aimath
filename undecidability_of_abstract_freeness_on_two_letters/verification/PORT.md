# Port and verification record

This document records the migration of the standalone `r4` Lean 4.33.1 supplement
for *Abstract freeness, finite presentability, and growth in free associative algebras*
(source commit `2338deb3d32a7c1e2fdc067958a61c13ead26324`, path
`abstract_freeness/undecidability_of_abstract_freeness_on_two_letters/lean`) to the
shared Public Lean / Palomar `v4.37.1` format.

## Toolchain and dependency pins

- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- Transitive Lake dependencies: pinned identically in `lake-manifest.json` with
  package name `AbstractFreenessFullPalomar` matching `lakefile.toml`.

## Key migration adjustments (`v4.33.1` → `v4.37.1` + Palomar module format)

1. Added `module`, `public import`, `@[expose] public section`, and
   `set_option autoImplicit false` across all 26 `.lean` files (`Challenge.lean`,
   `Solution.lean`, `Audit.lean`, `DecidingAbstractFreenessFull.lean`, and all 22
   modules under `DecidingAbstractFreenessFull/`).
2. Reused the `v4.37.1` / Mathlib `58f6e1abecd1` fixes across the shared modules
   (including private `import all Mathlib.Basic.Denumerable` and
   `import all Mathlib.Data.Rat.Denumerable` for the `ℚ`-encoding proof under Lean
   4.37.1's module opacity, `Mathlib.RingTheory.TwoSidedIdeal.Kernel`,
   `FreeMonoid.toList` injectivity/list induction, `AlgEquiv.ofCommutes`,
   `Subalgebra.equivOfEq`, `Nat.strong_induction_on` `ind` branch, and
   deprecation cleanups across `FiniteTapeVerifier.lean`, `TwelveMarkerPCP.lean`,
   `HomogeneousUpperBounds.lean`, `FixedDegreeFreeness.lean`,
   `PowerOfTwoClock.lean`, `PresentationAndGrowth.lean`, and
   `OneMarkerPathsCore.lean`), achieving 0 warnings outside `Challenge.lean`.
3. Created Mathlib-only `Challenge.lean` (996 lines, 52,015 bytes, 13 Mathlib
   `public import`s, 16 deliberate theorem `sorry`s, 0 `sorry`s in definitions)
   and `Solution.lean` (character-identical vocabulary definitions with explicit
   bridges to `DecidingAbstractFreenessFull`), plus `comparator.json` listing all
   16 headline endpoints and `permitted_axioms = ["propext", "Quot.sound",
   "Classical.choice"]`.
4. Fixed three statement-fidelity issues discovered during porting:
   - `IsSigma02CompleteEnc` quantifier corrected to `∃ m : ℕ, ∀ n : ℕ, R y m n`.
   - `HasBinaryPCPSolution` restored the nonempty-pair conjunct
     `∀ p ∈ inst, p.1 ≠ [] ∧ p.2 ≠ []`.
   - `binaryFixedLenCode` / `encodeWordToBinary` / `encodeRawPolyToBinary` aligned
     character-for-character to the library's one-hot prefix-free code and
     `Option` / `List.filterMap` encoding, with `[Primcodable K]` input instances
     matching `DecidingAbstractFreenessFull.instPrimcodable*` definitionally (including `ℚ`).
5. Eliminated Challenge/Solution elaboration drift for Comparator by:
   - Replacing tactic proofs in `encodeQuadBinomToSignedTwoLetter_valid` and
     `binaryFixedLenCode_len` with tactic-free `Exists.elim` / `dite_eq_left` terms
     (no `_private.*.match_*` auxiliary constants), and making `decodeCubicWord`,
     `cubicCode`, and `decodeCubicWord_flatMap` non-private.
   - Replacing `by simp` in `fourRuleSystem.weight_invertible` with
     `(congrArg IsUnit Matrix.det_one).mpr isUnit_one`.
   - Adding `public import Mathlib.RingTheory.LocalRing.Basic` and
     `public import Mathlib.LinearAlgebra.FreeModule.PID` to `Challenge.lean` so
     `Field → Nontrivial / StrongRankCondition` and `Module.Free / Module.Finite`
     instances in `canonCoreBasisFinset` synthesize identically in both files.
6. Extended `Audit.lean` with `module` header, all 174 original `r4` checks, the
   3 concrete fixture checks from `r4`'s `StatementCheck.lean`
   (`core_path_coordinate_check`, `affine_closing_slot_check`,
   `affine_coefficient_bit_length_check`), and all 16 `AbstractFreenessFullPalomar`
   Comparator endpoint checks (193 transitive axiom checks total).

## Verification results (2026-12-25)

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` from clean `.lake/build`:
  PASS (4,001 jobs, 16 intentional theorem `sorry`s only, 0 errors).
- `LAKE_ARTIFACT_CACHE=false lake build` from clean `.lake/build`:
  PASS (6,853 jobs, 0 errors, 0 warnings outside `Challenge.lean`).
- `lake env lean -DwarningAsError=true Audit.lean`:
  PASS (exit 0, 193 transitive axiom checks: 192 strictly within
  `{propext, Classical.choice, Quot.sound}` and `HomogVarAlphBoundedDegInput`
  depending on no axioms; 0 disallowed).
- `lake comparator --paranoid` (bubblewrap sandbox):
  PASS (`Your solution is okay!`) across all 6 independent kernels:
  - Lean paranoid kernel: accepts
  - `lean4lean` kernel: accepts (37,451 declarations)
  - `nanoda` kernel: accepts
  - `con-leche` kernel: accepts (37,454 declarations, parse 6.8s, check 51.9s, peak RSS 0.56 GiB)
  - `con-ron` kernel: accepts (37,454 declarations)
  - Lean default kernel: accepts
- Upstream `PalomarSubmission` validators (`c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`):
  - `source_requirements.inspect_lean_sources`: PASS (26 files checked, 0 errors;
    max source file 8,921 lines in `DecidingAbstractFreenessFull/HomogeneousUpperBounds.lean`).
  - `submission_contract.load_formalization_metadata`: PASS (`v0.4`).
  - `submission_contract.normalized_provenance`: PASS (`source-based`, `substantive-development`).
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `extern`) outside `Challenge.lean` and private-ref scan: 0 hits.
- Independent read-back review against `r4` `.tex`, `disclosure.tex`,
  `StatementCheck.lean`, `Audit.lean`, and `PUBLIC_LEAN_FORMAT.md`: 0 blockers;
  added `verification/PORT.md` + `verification/PROOF_SHA256SUMS` and recorded
  minor notes in `formalization.yaml` (`fidelity.divergences`) and `CLAIM_MAP.md`
  (ring-isomorphism theorems and `oneMarker_minimal_presentation` audited in
  `Audit.lean`, `EffectiveField.computable_eq`, and Hermite vs Smith normal form).
