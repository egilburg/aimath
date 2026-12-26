# A Counterexample to De Felice's Problem on Factorizing Codes

The [current report (r6)](https://github.com/egilburg/aimath/tree/defelice_factorizing_codes_with_a_letter-r6/defelice_factorizing_codes_with_a_letter) presents the results verified here. The formalization was developed against [the r5 report](https://github.com/egilburg/aimath/blob/b8997bed4405d345560e0d44026f3a4bdf360f6d/defelice_factorizing_codes_with_a_letter/defelice_factorizing_codes_with_a_letter.pdf). It formalizes the exact minimum size `1 + 12(q - 1)` of a positively factorizing counterexample to De Felice's Problem 3.1 over every finite alphabet of size `q ≥ 2` (Theorem 1), covering the universal lower bound for all finite maximal positively factorizing codes (with or without a single-letter codeword), prescribed-letter attaining witnesses evading both positive and integral shared-factor substitutions in both orientations, the binary specialization `q = 2`, the unary singleton boundary `q = 1`, the displayed 13-word binary witness `C₁₃` (Section 3), uniqueness of its normalized integral factors `P₁₃` and `S₁₃` (Lemma 2), De Felice's two-term-factor theorem (Section 4), and the `3 × 3` factor reduction to composition (Section 4).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 9 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 9 corresponding statements using the ported `r5` proof development across [DeFeliceLetterCode/](DeFeliceLetterCode/), [ReutenauerFactorization/](ReutenauerFactorization/), [BoundedCodeFactors/](BoundedCodeFactors/), and [BinaryNonfreeFactorization/](BinaryNonfreeFactorization/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a copy of the standalone `r5` formalization (18 modules across `BinaryNonfreeFactorization/`, `BoundedCodeFactors/`, `ReutenauerFactorization/`, `DeFeliceLetterCode/`, and root `DeFeliceLetterCode.lean`) ported to the Lean module system (`v4.37.1`). It refutes Problem 3.1 of De Felice (2006, p. 39), provides a self-contained proof of De Felice's two-term-factor theorem (2000), and cites Berstel–Perrin–Reutenauer (2009) and De Felice (2007) for context.

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `defelice_factorizing_codes_with_a_letter` and Comparator path `defelice_factorizing_codes_with_a_letter/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
