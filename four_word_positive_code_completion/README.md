# A sharp four-word obstruction to positive code completion

The [current report (r3)](https://github.com/egilburg/aimath/tree/four_word_positive_code_completion-r3/four_word_positive_code_completion) presents the results verified here. The formalization was developed against [the r2 report](https://github.com/egilburg/aimath/blob/b72b10628653266768f39461797789a2a8a12275/four_word_positive_code_completion/four_word_positive_code_completion.pdf). It proves Theorem 1(i)–(ii) (over any finite alphabet with two distinct letters `a, b`, the four-word code `W = {aa, aaba, abab, babab}` has an ordinary finite maximal completion, yet every code `X ⊇ W` fails bijective positive decomposition `S × X* × P → A*` for arbitrary languages `S, P ⊆ A*`), Theorem 1(iii) (minimum cardinality four) **conditional on the explicit `SmallCodeCompletion A` hypothesis** (the cited at-most-three-word completion theorem in Christophe Cordero's repository), the Section 2 factorization equivalence `1 - C = P (1 - A) S`, the Section 3 six-letter cut obstruction, Section 4's 111-word binary completion `C = 1 - Q₀ (1 - A) S₀` (adapted from Siyuan Li's MIT-licensed formalization) and alphabet enlargement preserving maximum length `15`, and Section 5's unary alphabet necessity, minimality of the single negative coefficient `-1` at `aaba` in `Q₀`, and consistency through length five.

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 10 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 10 corresponding statements using the ported r2 proof development in [FourWordCompletion/](FourWordCompletion/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

## Provenance, third-party code, and submission

This is a copy of the standalone r2 formalization ported to the Lean module system (`v4.37.1`). `FourWordCompletion/Li/` is adapted from Siyuan Li's MIT-licensed formalization (`SatoriYoukai/schutzenberger-counterexample@23a117132fbbf41099a13ebc510beecc0a87f773`); its full MIT license and copyright notice are preserved verbatim in [THIRD_PARTY_NOTICES.txt](THIRD_PARTY_NOTICES.txt) and [FourWordCompletion/Li/LICENSE-MIT.txt](FourWordCompletion/Li/LICENSE-MIT.txt). The cited three-word completion theorem (`SmallCodeCompletion A`) is taken as an explicit hypothesis in `theorem_1_least_size_four` and is not proved in this package.

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `four_word_positive_code_completion` and Comparator path
`four_word_positive_code_completion/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
