# Abstract freeness, finite presentability, and growth in free associative algebras

The [current report (r5)](https://github.com/egilburg/aimath/tree/undecidability_of_abstract_freeness_on_two_letters-r5/abstract_freeness/undecidability_of_abstract_freeness_on_two_letters) presents the results verified here. The formalization was developed against [the r4 report](https://github.com/egilburg/aimath/blob/2338deb3d32a7c1e2fdc067958a61c13ead26324/abstract_freeness/undecidability_of_abstract_freeness_on_two_letters/undecidability_of_abstract_freeness_on_two_letters.pdf). It formalizes Theorems 1 and 2, Propositions 3, 5, and 6, Corollary 4, the binary quadratic classification and decision algorithm, the 12-marker PCP reduction and homogeneous binary encoding, and the clocked finite-tape verifier (covering freeness cutoffs, `Π⁰₁`-completeness, finite presentability, canonical core presentations, reciprocal Hilbert series, and `Σ⁰₂`-completeness / nonfree-promised separation of finite presentability, rationality, and algebraicity).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 16 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 16 corresponding statements using the ported `r4` proof development in [DecidingAbstractFreenessFull/](DecidingAbstractFreenessFull/) and [DecidingAbstractFreenessFull.lean](DecidingAbstractFreenessFull.lean). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

The [claim map](verification/CLAIM_MAP.md#scope-of-the-general-results) identifies the general theorems checked in the library and the specializations compared in `Challenge.lean`. For example, the fixed-degree results hold for every infinite effective field and for varying extensions of every prime field. Comparator checks ℚ and extensions of 𝔽₂ for these two cases.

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

This is a copy of the standalone `r4` formalization (23 library modules across `DecidingAbstractFreenessFull/` and root `DecidingAbstractFreenessFull.lean`) ported to the Lean module system (`v4.37.1`). It answers Question 9 of Berstel–Perrin–Reutenauer (*Codes and Automata*, 2010, p. 593, and 23 January 2025 correction) in the homogeneous and bounded-degree settings and characterizes the complexity of finite presentability and Hilbert-series growth, strengthening and crediting the earlier unrestricted two-letter undecidability theorem of Astra 6.2 and Opus 5.5 under Christophe Cordero's supervision (27 November 2026).

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `undecidability_of_abstract_freeness_on_two_letters` and Comparator path
`undecidability_of_abstract_freeness_on_two_letters/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
