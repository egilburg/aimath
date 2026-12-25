# Recognizing abstractly free subalgebras

The [current report (r5)](https://github.com/egilburg/aimath/tree/deciding_abstract_freeness-r5/abstract_freeness/deciding_abstract_freeness) presents the results verified here. The formalization was developed against [the r4 report](https://github.com/egilburg/aimath/blob/2338deb3d32a7c1e2fdc067958a61c13ead26324/abstract_freeness/deciding_abstract_freeness/deciding_abstract_freeness_in_free_associative_algebras.pdf). It formalizes the sharp alphabet cutoff for recognizing abstractly free finitely generated subalgebras of `K⟨A⟩` over every fixed effective field `K` (including `𝔽₂` and `ℚ`): decidable when `|A| = 1` and undecidable when `|A| ≥ 2` even for homogeneous inputs, for both `K`-algebra isomorphism and unital ring isomorphism (Section 2), together with the unweighted one-marker cycle criterion and necessity of one-cell acyclicity (Section 3), undecidability of nonempty binary Post correspondence, the 12-state verifier compilation matching all 16 Appendix transition rows with the three-cell cycle lower bound, the computable degree-`k`/`2k` homogeneous binary block encoding and arbitrary `|A| ≥ 2` embedding (Section 4 and Appendix), and the computable one-letter Hermite-normal-form decision algorithm (Section 5).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 10 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 10 corresponding statements using the ported `r4` proof development in [DecidingAbstractFreeness/](DecidingAbstractFreeness/) and [DecidingAbstractFreeness.lean](DecidingAbstractFreeness.lean). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a copy of the standalone `r4` formalization (10 library modules across `DecidingAbstractFreeness/` and root `DecidingAbstractFreeness.lean`) ported to the Lean module system (`v4.37.1`). It answers Question 9 of Berstel–Perrin–Reutenauer (*Codes and Automata*, 2010, p. 593, and 23 January 2025 correction) in the homogeneous setting, strengthening the earlier unrestricted two-letter undecidability theorem of Astra 6.2 and Opus 5.5 under Christophe Cordero's supervision (27 November 2026) and giving a self-contained proof of the length-preserving one-marker cycle criterion and binary Post correspondence undecidability.

The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `deciding_abstract_freeness` and Comparator path `deciding_abstract_freeness/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-controlled material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
