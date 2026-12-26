# Analytic laws for recognizable prefix frequencies

The [current report (r3)](https://github.com/egilburg/aimath/tree/analytic_prefix_frequency_laws-r3/analytic_prefix_frequency_laws) presents the results verified here. The formalization was developed against [the r2 report](https://github.com/egilburg/aimath/blob/eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81/analytic_prefix_frequency_laws/analytic_laws_for_recognizable_prefix_frequencies.pdf). It formalizes Theorem 3.1 and Equations (1)–(6) and (12): for Boolean combinations of polynomial zero tests of finitely represented scalar word functions over an arbitrary commutative ring driven by an arbitrary-start finite-state labelled source on fixed positive edge support, there exists a common nonempty selector marker word `h` (chosen before the Boolean operation, initial state, and positive edge weights) such that the chronological prefix frequency converges almost surely and in `L¹` to a countable atomic mixture determined by the initial marker-free block gap, with strictly positive real-analytic weights, parameter-independent rational branch series that are real analytic on the positive parameter cone, finite joint vector laws, real-analytic mixed moments matching path integrals, and jointly holomorphic (and in transform variables entire) complex exponential transforms matching path integrals, together with the exact selector-to-source finite-prefix expectation coupling (Section 6.2).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 11 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 11 corresponding statements using the ported `r2` proof development in [SierpinskiFormal/](SierpinskiFormal/) and [SierpinskiFormal.lean](SierpinskiFormal.lean). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a copy of the standalone `r2` formalization (270 modules under `SierpinskiFormal/`, supplemented with `SourceInitialGapWeights.lean` from the original Lean 4.33.1 formal source so every `CLAIM_MAP` initial-gap weight theorem is included) ported to the Lean module system (`v4.37.1`).

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `analytic_prefix_frequency_laws` and Comparator path `analytic_prefix_frequency_laws/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
