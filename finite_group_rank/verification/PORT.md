# Verification of Perrin’s rank conjecture for bifix codes

[Report r3](https://github.com/egilburg/aimath/tree/finite_group_rank-r3/finite_group_rank) · [Claim map](CLAIM_MAP.md) · [Reproduction commands](../README.md#verification-commands)

The local checks of 31 December 2026 apply to the unchanged proof, audit, statement and build inputs. For r3 the reader documentation, metadata and checksum list were updated. The eight holes in the isolated statement file are intentional. [Solution.lean](../Solution.lean) imports the proof library independently. The [audit](../Audit.lean) includes every theorem named in [comparator.json](../comparator.json).

- **Source document:** *Perrin's rank conjecture for bifix codes* (Draft 4, 31 December 2026)
- **Package namespace:** `FiniteGroupRankConjecturePalomar`
- **Toolchain:** `leanprover/lean4:v4.37.1` (`Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`)
- **Pinned Mathlib revision:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Platform:** `Linux 6.18.65 x86_64 GNU/Linux`
- **Date:** 2026-12-31
- **Environment:** local verification (no hosted verification step ran)

## Package Summary

- **12 `.lean` files, 11,174 lines** (largest file: `FiniteGroupRankConjecture/LowerBound.lean`, 2,426 lines; well under the 10,000-line Palomar limit).
- **`Challenge.lean`:** 549 lines, 26,677 bytes, Mathlib-only imports, `module` header, zero `String`/`Char` primitives, zero tactics in definitions or theorem types, 8 deliberate `sorry` stubs.
- **`Solution.lean`:** 285 lines, unconditional `sorry`-free proofs of all 8 Comparator targets, matching `Challenge.lean` theorem types with 0 `pp.all` diff lines.
- **`Audit.lean`:** 126 lines, `#check` and `#print axioms` audit of 26 internal library declarations plus all 8 Palomar endpoints (34 total).
- **`comparator.json`:** strictly Palomar-standard (`permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`, no `external_kernels`).

## Verification Results

1. **Clean `Challenge.lean` build (`rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build Challenge`)**
   - Exit code: `0` (`Build completed successfully (2803 jobs).`)
   - Errors: `0`
   - Warnings: `8` (only the 8 deliberate theorem `sorry` warnings on lines 303, 345, 392, 414, 477, 506, 516, 524; `0` outside `Challenge.lean`).
2. **Clean full build (`rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build`)**
   - Exit code: `0` (`Build completed successfully (6697 jobs).`)
   - Errors: `0`
   - Warnings: `8` (`0` outside `Challenge.lean`).
3. **Axiom audit (`lake env lean -DwarningAsError=true Audit.lean`)**
   - Exit code: `0`, `0` errors, `0` warnings.
   - All `34` audited declarations use only axioms from `{propext, Classical.choice, Quot.sound}`.
4. **Sandboxed 6-kernel Comparator (`LAKE_ARTIFACT_CACHE=false lake comparator --paranoid`)**
   - Exit code: `0`, verdict: `Your solution is okay!`
   - `Lean paranoid`: accepted
   - `lean4lean`: accepted (`27,077` declarations checked)
   - `nanoda`: accepted
   - `con-leche`: accepted (`27,080` declarations, `--verified`; parse `3.2s`, check `16.594s` wall, 2 workers, `32.635s` busy, `0.29 GiB` peak RSS)
   - `con-ron`: accepted (`27,080` declarations, `--verified`)
   - `Lean default`: accepted

These results depend on the Lean toolchain, the pinned imports and the comparison software. The checks cover the encoded claims. AI review assessed their correspondence to the report separately. No human expert review is recorded.
