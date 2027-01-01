# Local Verification Receipts (`PORT.md`)

Verification date: **2027-01-01**

## Environment

- **OS / Kernel:** `Linux 6.18.65 x86_64 GNU/Linux`
- **Toolchain:** `leanprover/lean4:v4.37.1`
  - `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
- **Mathlib revision (`lake-manifest.json`):** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Sandbox:** `bubblewrap 0.9.0`
- **Artifact cache:** disabled (`LAKE_ARTIFACT_CACHE=false`) on every build and Comparator check.
- **Hosted GitHub Actions:** disabled / unrun; all verification below was executed locally.

## Clean Verification Gate Results

| Check | Command | Exit | Wall (s) | Peak RSS (KiB) | Result |
|---|---|---:|---:|---:|---|
| Clean Challenge build | `rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build Challenge` | 0 | 5.81 | 1,037,088 | 0 errors; 14 intentional theorem `sorry` stubs only (0 non-`Challenge` warnings) |
| Clean full build | `rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build` | 0 | 441.37 | 2,831,620 | 0 errors; 0 warnings outside `Challenge.lean` (14 intentional `Challenge.lean` `sorry` stubs only) |
| Full axiom audit | `lake env lean -DwarningAsError=true Audit.lean` | 0 | 3.83 | 2,831,620 | 0 errors, 0 warnings; 53 declarations (14 Comparator endpoints + 39 internal theorems), all strictly `⊆ {propext, Classical.choice, Quot.sound}` |
| 6-kernel Comparator | `LAKE_ARTIFACT_CACHE=false lake comparator --paranoid` | 0 | 765.82 | 628,152 | `Your solution is okay!` (all 6 kernels accepted) |

## Six-Kernel Comparator Outcomes (`--paranoid`, `bubblewrap`)

1. **Lean paranoid kernel:** accepts the solution
2. **`lean4lean`:** accepts the solution (`34,761` declarations checked)
3. **`nanoda`:** accepts the solution
4. **`con-leche`:** accepts the solution (`34,764` declarations, `--verified`, parse `3.8s`, check `43.1s`, peak RSS `0.39 GiB`)
5. **`con-ron`:** accepts the solution (`34,764` declarations, `--verified`)
6. **Lean default kernel:** accepts the solution

All 14 Comparator headline endpoints in `comparator.json` matched between `Challenge.lean` and `Solution.lean` with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.

## Static and Structural Checks

- `Challenge.lean`: `405` physical lines, `20,043` bytes (limits: `≤ 1,000` lines, `≤ 100 KiB`), Mathlib-only imports, tactic-free definitions and theorem types, zero `String`/`Char.ofNat` primitives.
- All 20 `.lean` files carry `module` headers and are well under `10,000` lines (largest: `DegreeMultiply.lean`, `5,530` lines).
- `source_requirements.inspect_lean_sources` (package): `20` files checked, `0` issues.
- `submission_contract.load_formalization_metadata` & `normalized_provenance`: passed (`result_origin: "source-based"`, `repository_role: "substantive-development"`).
- `FullCyclesInPrefixCodes/Alternating10.lean` (`alt10AVal` / `alt10BVal`): verified state-for-state across all 74 states against `automata/alternating10.csv`.
- Independent read-back review against the `r2` report found zero critical defects; minor docstring/note clarifications applied before the final clean verification run above.
- Forbidden token scan (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`) outside `Challenge.lean`: 0 code occurrences.
- `verification/PROOF_SHA256SUMS`: generated over the final standalone package source, config, and metadata files (excluding `.lake/` and `verification/PROOF_SHA256SUMS` itself).
