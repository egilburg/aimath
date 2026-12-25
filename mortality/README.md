# Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids

The [current report (r5)](https://github.com/egilburg/aimath/tree/mortality-r5/mortality) presents the results verified here. The formalization was developed against [the r4 report](https://github.com/egilburg/aimath/blob/eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81/mortality/exponential_mortality_bound_for_finite_real_matrix_monoids.pdf). For a family of real or rational `n × n` matrices whose entire product monoid is finite with minimum rank `s`, it proves that a word attaining rank `s` has length at most `B(n, s) = n 2^(n - s) - n(n + 1)/2 + s(s - 1)/2` (Theorem 2.1, specializing to `B(n, 0)` for mortality with the exact `2^(n - 2)(n - 1)(n - 2)` improvement over `r2` in eq. (1)), the sharp universal planar mortality threshold `4` with an explicit integer attaining pair `(R, P)` (Theorem 6.1), additive mortality bounds along invariant flags with exact `k_1 + 4 k_2` and linear `2 dim(E)` bounds for small factors (Theorem 7.1), sharp independent integer block systems of dimension `k_1 + 2 k_2` and real irreducibility of the planar block (Proposition 7.2), a bounded individually periodic planar counterexample ruling out uniform bounds without finiteness of the whole monoid (Proposition 8.1), and existence of a valid minimum-rank straight-line program with at most `n^3 + n^2 + 3n + 1` gates, expanded length at most `B(n, s)`, and verified monoid evaluation semantics (Theorem 9.1).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 18 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 18 corresponding statements using the ported `r4` proof development in [FiniteMonoidMortality/](FiniteMonoidMortality/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

## Build and verify

Run these commands from this project directory in a fresh checkout of
[aimath](https://github.com/egilburg/aimath/tree/lean). The only external build
dependencies are the pinned Lean toolchain, Mathlib and its pinned public
dependencies. Linux with bubblewrap and working user namespaces is needed for
the source-mode Comparator check.

```sh
LAKE_ARTIFACT_CACHE=false lake build Challenge
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
```

The project builds Mathlib from source when its cache is unavailable. A compatible dependency cache can save time. The independent kernels come with the pinned Lean toolchain.

## Provenance and submission

This is a copy of the standalone `r4` formalization (25 focused modules under `FiniteMonoidMortality/`) ported to the Lean module system (`v4.37.1`). The invariant-subspace concatenation method follows Almeida and Steinberg (2009), the planar witness realizes the classical Černý (1964) three-state construction on its zero-sum plane, and finite-group averaging / symmetric-matrix lifting have antecedents in Protasov and Voynov (2017).

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `mortality` and Comparator path `mortality/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
