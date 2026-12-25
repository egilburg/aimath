# Completing codes in periodic shifts

The [current report (r4)](https://github.com/egilburg/aimath/tree/completing_codes_in_periodic_shifts-r4/completing_codes_in_periodic_shifts) presents the results verified here. The formalization was developed against [the r3 report](https://github.com/egilburg/aimath/blob/564ffc01f230a1d7b1abb1d1d96a8881b184f707/completing_codes_in_periodic_shifts/completing_codes_in_periodic_shifts.pdf). For the orbit `S` of a periodic sequence over a finite alphabet `A`, it proves that any uniquely decipherable code `X ⊆ Fact(S) ∩ A⁺` extends to a uniquely decipherable code `Y ⊆ Fact(S) ∩ A⁺` complete in `S` by adding at most one word, chosen as a positive power of an unbordered least-period word when `X` is incomplete. It also proves unbordered-power overlap rigidity and Lemma 3, the Section 5 phase-graph acyclicity and explicit length bounds `h(p + 1) - 2` and `(h + 1)p + h - 2`, Corollary 4 for finite unions of `r` periodic orbits with at most `r` additions, and both binary examples (Example 2 and the Section 3 bordered counterexample).

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 10 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 10 corresponding statements unconditionally using the complete r3 proof development in [PeriodicShiftCodes/](PeriodicShiftCodes/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a copy of the standalone r3 formalization ported to the Lean module system. The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `completing_codes_in_periodic_shifts` and Comparator path
`completing_codes_in_periodic_shifts/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-created material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
