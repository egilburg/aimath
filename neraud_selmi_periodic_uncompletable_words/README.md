# A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words

The [current report (r6)](https://github.com/egilburg/aimath/tree/neraud_selmi_periodic_uncompletable_words-r6/neraud_selmi_periodic_uncompletable_words) presents the results verified here. The formalization was developed against [the r5 report](https://github.com/egilburg/aimath/blob/93f2bfc4e950cc16ccddf4e331538d1dad30224a/neraud_selmi_periodic_uncompletable_words/neraud_selmi_periodic_uncompletable_words.pdf). It formalizes the explicit height-five binary prefix code refuting the Néraud–Selmi repeated-separator conjecture with exact separator minimum six (Theorem 1), the boundary-cycle and height-exponent characterizations (Lemmas 2–3), the shortest excluded period eleven (Corollary 4), delay-zero minimality of height five over every finite alphabet with at least two letters (Theorem 5 and Corollary 6), the explicit binary lift for every height `k ≥ 88` with exact minimum repeated gap `10k/9 + O(1)` and its unique-root saturation ruling out every uniform `k + C` cap (Theorem 7 and corollaries), the `O(log(k + 1))` and bidirectional `≤ 2` varying-gap bounds for finite-delay codes with gaps of length at most `2k - 1` (Theorem 8), the shortest ordinary missing factor length 20 (Appendix A), and the height-87 endpoint and exact onset 88 of the construction (Appendix B).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 14 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 14 corresponding statements using the ported `r5` proof development in [NeraudSelmiPeriodic/](NeraudSelmiPeriodic/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a copy of the standalone `r5` formalization (8 modules under `NeraudSelmiPeriodic/` plus root `NeraudSelmiPeriodic.lean`) ported to the Lean module system (`v4.37.1`). It refutes the repeated-separator conjecture stated by Néraud and Selmi (2001, §5.2, p. 161) and compares length bounds against Fici–Pribavkina–Sakarovitch (2010), Gusev–Pribavkina (2011), Mika–Szykuła (2021), Kiefer–Mascle (2019), Chandelkar–Chadha (2026), and Carpi–D'Alessandro (2016).

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `neraud_selmi_periodic_uncompletable_words` and Comparator path `neraud_selmi_periodic_uncompletable_words/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
