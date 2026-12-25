# A binary transfer for ordered factorizations and a five-factor overlap bound

The [current report (r6)](https://github.com/egilburg/aimath/tree/binary_transfer_for_ordered_factorizations-r6/binary_transfer_for_ordered_factorizations) presents the results verified here. The formalization was developed against [the r5 report](https://github.com/egilburg/aimath/blob/34afb790e98efaf41811554ebca237b507ed4836/binary_transfer_for_ordered_factorizations/binary_transfer_for_ordered_factorizations.pdf). It proves Theorem 1 (same-arity binary transfer of any finite-alphabet ordered factorization whose last factor's nonempty words share an initial letter, preserving and reflecting slot membership, freeness, and regularity via an injective monoid morphism) and Theorem 2 (over any alphabet, in a five-factor ordered factorization, freeness of the middle factor is equivalent to Krob's overlap delay condition `C(4, 4)` and to `C(p, q)` for some finite pair). It also proves the Section 2 stability criterion, the explicit four-letter and binary regular five-factor examples with nonfree, infinitely generated middle failing every `C(p, q)`, unary alphabet minimality, and slot-wise overlap pullback.

[Challenge.lean](Challenge.lean) defines the statements and their mathematical vocabulary using only Mathlib imports. Its 9 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 9 corresponding statements unconditionally using the complete r5 proof development in [BinaryTransfer/](BinaryTransfer/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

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

This is a copy of the standalone r5 formalization ported to the Lean module system. The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are
`egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit with project
path `binary_transfer_for_ordered_factorizations` and Comparator path
`binary_transfer_for_ordered_factorizations/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-created material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
