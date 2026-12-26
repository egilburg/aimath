# The Complexity of Finite Maximal Code Inclusion

The [current report (r7)](https://github.com/egilburg/aimath/tree/complexity_of_finite_maximal_code_inclusion-r7/complexity_of_finite_maximal_code_inclusion) presents the results verified here. The formalization was developed against [the r6 report](https://github.com/egilburg/aimath/blob/dfd0fc2c14b516bda4af0dd3118ad709baee81ad/complexity_of_finite_maximal_code_inclusion/complexity_of_finite_maximal_code_inclusion.pdf). It formalizes that ordinary and positive finite maximal code inclusion are unconditionally NP-hard over variable alphabets even on codes of word length at most `30`, and NP-complete for every fixed output-length cap `L ≥ 61` (Theorem 1, with polynomial-size positive completions of word length at most `61` on satisfiable instances and exclusion over every finite superalphabet on unsatisfiable instances), together with residue-class factorization (Lemma 3 and pins orientation), degree forcing and low-slice locking below the `r`-th `b`-slice (Lemma 4), unconditional NP-completeness of all four logarithmically capped binary inclusion variants (Theorem 2, with distinct-codeword cardinality guards), and unconditional Cook–Levin NP-completeness of the exact encoded NAE-3SAT and Graph 3-Colorability source languages under Mathlib's finite-alphabet `Turing.FinTM2` model.

[Challenge.lean](Challenge.lean) defines the statements and their mathematical and complexity vocabulary using only Mathlib imports. Its 19 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 19 corresponding statements using the ported `r6` proof development across [ComplexityFMCInclusion/](ComplexityFMCInclusion/), [ReutenauerFactorization/](ReutenauerFactorization/), [BoundedCodeFactors/](BoundedCodeFactors/), and [BinaryNonfreeFactorization/](BinaryNonfreeFactorization/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a port of the standalone `r6` formalization (`ComplexityFMCInclusion/`, `ReutenauerFactorization/`, `BoundedCodeFactors/`, and `BinaryNonfreeFactorization/`) to the Lean module system (`v4.37.1`). To satisfy the 10,000-line per-file source limit, `ComplexityFMCInclusion/TM2Algorithms.lean` (11,436 lines in `r6`) is cleanly split along its section boundary into `ComplexityFMCInclusion/TM2AlgorithmsBase.lean` and `ComplexityFMCInclusion/TM2Algorithms.lean`, and the shared structured multi-stack TM2 compiler uses the modularized `BoundedCodeFactors/TM2Compiler.lean` module in place of the monolithic 11,248-line `PolyTime.lean` file.

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `complexity_of_finite_maximal_code_inclusion` and Comparator path `complexity_of_finite_maximal_code_inclusion/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
