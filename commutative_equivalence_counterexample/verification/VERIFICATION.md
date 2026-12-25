# Verification Receipt

## Source and proof scope

- **Source report**: *A counterexample to the commutative equivalence conjecture* (public r2, 22 December 2026), `egilburg/aimath` at commit `f989696ed5caf3e5fdc8443c041a3418c627df16` (`commutative_equivalence_counterexample/`, TeX SHA-256 `ebe90dfcae0806248a6d7875532afcd17cc881bbfe8c39c6b1ef7473c3f46847`).
- **Scope**: The ten statements cover Theorems 1 and 2, Corollary 3 and the additional results listed in the claim map (Theorem 1 existential and explicit 307-word witness, Section 4 direct word-convolution unique decipherability, Section 5 unique negative quotient coefficient `-1` at `a^5 b^4`, Section 6 code properties including direct synchronization via `(aabaaa, baba)`, Theorem 2 complete irreducibility of both degree-10 factors `polyP` and `polyQ` in `ℤ[a, b]`, Section 6 letter-probability mean-length and nonnegative `polyQPos` identities, Section 7 obstruction of 127 places out of 126, finite completion of the 39 words and failure of positive factorization, and Corollary 3 exact amplified family `codeCr` and unbounded negative counts and magnitudes). Section 7's optional external comparison with S. Li's third-party 111-word file is not bundled in `aimath` and is intentionally excluded as noted in the report's `CLAIM_MAP.txt`.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Architecture and Palomar intake checks

1. **Pinned toolchain and dependencies**: Lean `v4.37.1` (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`, within Palomar's `verso-toolchains.json` window `["v4.37.0", "v4.37.1", "v4.38.0-rc2"]`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` pinned in `lake-manifest.json`.
2. **Lean 4 module system & file limits**: All 10 `.lean` source files use `module`, `public import`, and `@[expose] public section`. `Challenge.lean` is 340 lines (14,509 bytes, Mathlib-only imports, well below the 1,000-line / 100 KiB Palomar ceiling). The largest proof module is `CommutativeEquivalenceCounterexample/Irreducibility.lean` at 1,142 lines (well below the 10,000-line ceiling).
3. **Zero trust holes**: Zero `sorry`, zero `admit`, zero `native_decide` (`Lean.ofReduceBool`), zero custom axioms, zero `unsafe` or `@[implemented_by]` in `Solution.lean` or `CommutativeEquivalenceCounterexample/`. All 10 intentional `sorry`s are strictly confined to `Challenge.lean`.
4. **Metadata**: `formalization.yaml` (v0.4) starts from `aimath:lean/formalization-defaults.yaml`, parses cleanly with standard YAML parsers, and aligns 10-for-10 with `comparator.json`.

## Build, audit, Comparator, and read-back receipt

All verification commands were executed in an isolated Linux checkout with `bubblewrap` (`bwrap`) against the exact file hashes recorded in [PROOF_SHA256SUMS](PROOF_SHA256SUMS):

- **`LAKE_ARTIFACT_CACHE=false lake build Challenge`** (independent statement check): exit 0, with only the 10 intentional theorem `sorry`s.
- **`LAKE_ARTIFACT_CACHE=false lake build`** (clean rebuild of all project modules from scratch): exit 0 (`Build completed successfully (4183 jobs)`), 0 errors, 0 warnings outside `Challenge.lean`.
- **`lake env lean -DwarningAsError=true Audit.lean`**: exit 0, 0 warnings; every audited library theorem and all 10 `CommutativeEquivalenceCounterexamplePalomar.*` Comparator endpoints report transitive axiom footprints strictly within `[propext, Classical.choice, Quot.sound]`.
- **`LAKE_ARTIFACT_CACHE=false lake comparator --paranoid`** (Linux `bubblewrap` sandbox): exit 0 (`Your solution is okay!`), accepted by all six kernels:
  - Lean paranoid kernel: accepted
  - `lean4lean` kernel: accepted (21,641 declarations checked)
  - `nanoda` kernel: accepted
  - `con-leche` kernel: accepted (21,644 declarations `--verified`)
  - `con-ron` kernel: accepted (21,644 declarations `--verified`)
  - Lean default kernel: accepted
- **Independent semantic read-back** (`set_option pp.funBinderTypes true`): `#print` across all 31 load-bearing definitions and `#check` across all 10 Comparator endpoints confirmed byte-for-byte identity between `Challenge` and `Solution` and clause-by-clause fidelity against the r2 manuscript.

The [claim map](CLAIM_MAP.md) distinguishes the formal conclusions from the route taken in the report. The verification covers the stated propositions. Cited general theorems, interpretation of the algebraic identities, and intermediate tables remain part of the exposition.
