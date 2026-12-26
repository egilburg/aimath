# Port and verification

## Source and proof scope

This standalone Lean `v4.37.1` project formalizes *Groups of codes: Local degree and the Frobenius question* ([public r1](https://github.com/egilburg/aimath/blob/6051350feba02c0a2a91b1dccac71431d7454ae3/groups_of_codes_question_5/groups_of_codes_question_5.pdf) / [edition r2](https://github.com/egilburg/aimath/tree/groups_of_codes_question_5-r2/groups_of_codes_question_5), 26 December 2026) directly in the Lean `v4.37.1` module system following the shared public Lean format.

Scope (100% unconditional, PDF section numbering after the Section 1 disclosure):
- **Section 3 (Faithful local action)**, **Theorem A (Question 5b upper bound, empty-code failure, binary equality for all `n`, Sections 2–4)**, **Section 5 (Explicit binary sharpness family `X_d`)**, **Section 6 (Flower vs. proper-prefix decoder identification)**, **Section 7 (Kraft–McMillan inequality and maximality criterion)**, **Theorem B (Question 5c Frobenius exclusion for degree `d ≥ 4`, ruling out `D_5`, Sections 6–10)**, and **Section 10, p. 8 (Sharpness at degree three)**, exposed as 8 unfolded Comparator endpoints in `Challenge.lean` and proved in `Solution.lean`.
- 19 key internal structural lemmas across all mathematical sections audited in `Audit.lean`.
- 100% of declarations are unconditionally proved with zero external hypotheses and zero custom axioms.

## Architecture and packaging

1. Pin Lean `v4.37.1` (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and the matching Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with a committed `lake-manifest.json`.
2. Structure all 13 tracked `.lean` source files in Lean's module system (`module`, `public import`), with `@[expose] public section` and `set_option autoImplicit false` across all 11 proof and definition modules (`Challenge.lean`, `Solution.lean`, and all 9 files in `GroupsOfCodesQuestion5/`), keeping every file well below the 10,000-line limit (largest file: `FrobeniusExclusion.lean` at 1,970 lines; total: 12,611 lines across 13 files).
3. Place the unfolded mathematical vocabulary and 8 headline theorem statements in `Challenge.lean` (380 lines, 19,921 bytes; well within the 1,000-line / 100 KiB limit; 5 Mathlib-only `public import`s; `sorry` confined strictly to the 8 theorem bodies; zero `String`/`Char` primitives). Mirror the definitions in `GroupsOfCodesQuestion5/Defs.lean` so `Solution.lean` proves all 8 targets without importing `Challenge.lean`, and enumerate all 8 targets in `comparator.json`.
4. Record v0.4 project metadata (`formalization.yaml`) with default human attribution `egilburg`, statement correspondence (`verification/CLAIM_MAP.md`), root `LICENSE.txt` (CC BY 4.0), and `THIRD_PARTY_NOTICES.txt`.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build, audit, and Comparator receipt

Verified locally on 26 December 2026 under Lean `v4.37.1` / Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`:

- **`LAKE_ARTIFACT_CACHE=false lake build Challenge`**: PASS (2,019 jobs; 380 lines, 19,921 bytes, 5 Mathlib-only imports; only the 8 deliberate `sorry` warnings on the theorem stubs).
- **Clean full build (`rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build`)**: PASS (4,145 jobs; 0 errors, 0 warnings outside `Challenge.lean`).
- **Axiom audit (`lake env lean -DwarningAsError=true Audit.lean`)**: PASS (0 errors, 0 warnings; all 27 audited declarations — 19 internal library theorems + all 8 `GroupsOfCodesQuestion5Palomar.*` Comparator endpoints — depend strictly on `{propext, Classical.choice, Quot.sound}`).
- **Independent 6-kernel Comparator (`LAKE_ARTIFACT_CACHE=false lake comparator --paranoid`, `bubblewrap`)**: PASS across all 6 kernels (`Your solution is okay!`):
  - `Lean paranoid`: accepted
  - `lean4lean`: accepted (23,554 declarations checked)
  - `nanoda`: accepted
  - `con-leche`: accepted (23,557 declarations, `--verified`, 13.0s, 0.27 GiB peak RSS)
  - `con-ron`: accepted (23,557 declarations, `--verified`)
  - `Lean default`: accepted
- **Upstream `PalomarSubmission` validators**: PASS (`source_requirements.inspect_lean_sources`: 13 package files and whole `aimath:lean` checkout with 0 violations; `submission_contract.load_formalization_metadata` & `normalized_provenance`: valid v0.4 metadata, `result_origin: source-based`, `repository_role: substantive-development`).
- **Integrity and hygiene checks**: `sha256sum -c verification/PROOF_SHA256SUMS` all OK; 0 forbidden code tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`) outside `Challenge.lean`; 0 `String`/`Char.ofNat` tokens in `Challenge.lean`/`Solution.lean`; independent read-back review completed against the accompanying report.
