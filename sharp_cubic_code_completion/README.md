# Sharp Order Bounds and a Complexity Transition for Finite Maximal Code Completion

Standalone Lean 4 (`v4.37.1`) formalization of *Sharp order bounds and a
complexity transition for finite maximal code completion* (`r5`), organized in
the Palomar Comparator layout.

## Contents

- `Challenge.lean` — Mathlib-only statement file (694 lines, 33,404 bytes)
  defining the mathematical vocabulary, `Turing.FinTM2` complexity classes,
  and all 19 headline theorem statements (with deliberate theorem `sorry`s for
  Comparator).
- `Solution.lean` — Byte-identical vocabulary definitions plus private bridges
  and complete `sorry`-free proofs of all 19 Comparator endpoints.
- `Audit.lean` — Comprehensive audit checking all 19 Comparator endpoints in
  `SharpCubicCodeCompletionPalomar`, all 78 original `r4` `Audit.lean`
  declarations in `SharpCubicCodeCompletion`, and all 4 declarations in
  `SharpCubicCodeCompletion.Review` (101 declarations total, using only axioms from
  `{propext, Classical.choice, Quot.sound}`).
- `comparator.json` — Comparator manifest pinning the 19 endpoints and
  permitted axioms.
- `formalization.yaml` — Package metadata (`v0.4`).
- `SharpCubicCodeCompletion.lean`, `SharpCubicCodeCompletion/*`,
  `ReviewChecks.lean`, `ShorAndStrongTriangle/*` — Ported proof libraries.
- `BinaryNonfreeFactorization/*`, `BoundedCodeFactors/*`,
  `ReutenauerFactorization/*`, `ComplexityFMCInclusion/*` — Reused prerequisite
  libraries (including modularized `BoundedCodeFactors/TM2Compiler.lean` and
  split `TM2AlgorithmsBase.lean` + `TM2Algorithms.lean`, all ≤ 10,000 lines).
- `verification/CLAIM_MAP.md` — Claim-to-declaration map covering all 19
  Comparator endpoints and the 82 audited library declarations.
- `verification/PORT.md` — Migration notes (`v4.33.1` → `v4.37.1`) and
  verification receipts.
- `verification/PROOF_SHA256SUMS` — SHA-256 checksums of all package files.
- `LICENSE.txt` (CC BY 4.0) and `THIRD_PARTY_NOTICES.txt`.

## Verification commands

Requires Elan (toolchain `leanprover/lean4:v4.37.1`) and `bubblewrap` for the
sandboxed multi-kernel Comparator run.

```sh
LAKE_ARTIFACT_CACHE=false lake build Challenge
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
LAKE_ARTIFACT_CACHE=false lake comparator --paranoid
sha256sum -c verification/PROOF_SHA256SUMS
```

Every `.lean` file begins with a `module` header and stays well within the
10,000-line per-file source cap (largest file: `SharpCubicCodeCompletion/Cap2PolyTime.lean`,
6,833 lines).

## Scope notes

- `theorem_1_decidable_reconstruct` in `Challenge.lean` states finite-witness
  existence in `Prop`. The proof uses the executable `solveCap3`.
  Part B of `Audit.lean` checks the soundness and success criteria for
  `solveCap3` and `solveCap3Alpha`, plus `decidable_hasCapCompletion3`.
- `lemma_5_unary_row_criterion` states bounded finite-list solution existence.
  Part B checks `lem_unary_row` and `solveUnaryRow_sound` for the executable
  `solveUnaryRow`. In the two statement comments about solvers, “audited
  directly” refers to these results about the procedures.
- Complexity claims use explicitly spelled finite alphabets and words under
  Mathlib's finite-alphabet `Turing.FinTM2` verifier model.
- Capped and unrestricted finite maximal code completion are distinct problems.
- No independent human expert review is recorded.
