# Perrin’s rank conjecture for bifix codes

[Report r3](https://github.com/egilburg/aimath/tree/finite_group_rank-r3/finite_group_rank) · [Claim map](verification/CLAIM_MAP.md) · [Verification record](verification/PORT.md)

The ten-word binary example has degree eight and rank three. Conjecture 1 of Berstel et al. (2012) would require seventeen words. This project proves the counterexample, the replacement lower bounds and their sharpness at unbounded degrees for each fixed rank at least two. It formalizes the mathematics of Draft 4 of 31 December 2026, retained in [r2](https://github.com/egilburg/aimath/tree/finite_group_rank-r2/finite_group_rank) and r3.

## Contents

- `Challenge.lean` — standalone Mathlib-only problem statement (549 lines, 26,677 bytes, tactic-free definitions, zero `String`/`Char` primitives, 8 Comparator theorem stubs in `FiniteGroupRankConjecturePalomar`).
- `Solution.lean` — unconditional `sorry`-free proofs of all 8 Comparator targets.
- `Audit.lean` — `#check` and `#print axioms` audit over 26 internal library declarations and all 8 Comparator endpoints (34 total).
- `FiniteGroupRankConjecture/` — modular proof library:
  - `Defs.lean` — codes, partial deterministic automata, syntactic monoid, full maximal subgroup, minimum generator count, free preimage subgroup, binary template, ten-word code, target/monomial affine groups, and bound predicates.
  - `LowerBound.lean` — syntactic equivalence, branching bound `k ≤ 1 + C(n - 1, d)`, uniform lower bound (`k ∈ {0, 1} → n ≥ 1`, `k = 2 → n ≥ d + 1`, `k ≥ 3 → n ≥ d + 2`), empty-code remark, folded-SCC `k ≤ r_H` link, and `k = 0 < r_H = 2` witness (`X = {a, b}`).
  - `BinaryTemplate.lean` — general binary bifix template, trim minimal decoder, two-move lemma, rank-2 sharpness family (`n = d + 1, H ≃* S_d, k = 2`), cyclic one-word codes (`H ≃* C_d`), even-`N` idempotent, and omission-graph tree-access reduction.
  - `TenWord.lean` — explicit 10-word binary bifix code of degree `8` with transitive syntactic group of order `32`, exact minimum generator count `3` (`10 < 17`), and degree-8/rank-3 minimality (`10 ≤ |X|`).
  - `MonomialRank.lean` — exact minimum generator count `k` of `(K* ≀ C_2) ⋉ F^2` over characteristic-2 finite fields with `|K| ≥ 4` and `[F : K] = 2k - 2`.
  - `ProjectiveLine.lean` — fixed subfield `K = GF(t)` inside `F = GF(t^h)`, trace/norm lemmas, `2 × 2` projective matrices, norm-1 cycle, and parameter selection avoiding exceptional `η` and `w`.
  - `FieldFamily.lean` — infinite binary bifix family of size `2q + 2` and degree `2q` with full transitive syntactic group isomorphic to `(K* ≀ C_2) ⋉ F^2` and exact rank `k`.
  - `BestCoefficients.lean` — unbounded-degree corollary and sharp additive (`b(k) = 2` for `k ≥ 3`, `b(2) = 1`) and multiplicative (`f(k) = 1` for `k ≥ 2`) coefficients.
- `comparator.json` — Palomar Comparator configuration for the 8 endpoints (standard axioms `{propext, Quot.sound, Classical.choice}`).
- `formalization.yaml` — Palomar `v0.4` metadata.
- `verification/` — `CLAIM_MAP.md`, `PORT.md`, and `PROOF_SHA256SUMS`.

## Verification commands

Use Lean `v4.37.1` on Linux with `bubblewrap`, Git and the dependencies pinned by `lake-manifest.json`. Run in this folder as a non-root user in a fresh checkout. Keep the dependencies and move the first local build aside before the full build.

```bash
export LAKE_ARTIFACT_CACHE=false
lake build Challenge
mv .lake/build .lake/challenge-build
lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
sha256sum -c verification/PROOF_SHA256SUMS
```

The eight deliberate theorem holes in the statement file produce warnings. No proof depends on them. See [the verification notes](verification/PORT.md) for the checks and their scope.

## License

Licensed under CC BY 4.0 (`LICENSE.txt`). See `THIRD_PARTY_NOTICES.txt` for toolchain and Mathlib attribution.
