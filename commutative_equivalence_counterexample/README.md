# A counterexample to the commutative equivalence conjecture

The [r3 report](https://github.com/egilburg/aimath/tree/commutative_equivalence_counterexample-r3/commutative_equivalence_counterexample)
presents this proof and explains the ten claims. The source for the
formalization was [the r2 report](https://github.com/egilburg/aimath/blob/f989696ed5caf3e5fdc8443c041a3418c627df16/commutative_equivalence_counterexample/a_counterexample_to_the_commutative_equivalence_conjecture.pdf).

This Lean 4 project constructs the explicit 307-word binary code `codeC` (maximum length 21) from the noncommutative factorization $1 - C = P(1 - A)(U + (H - 1)X)$ with $X = \mathtt{abbb}$, proves unique decipherability directly by word convolution and maximality via the Kraft–McMillan inequality, proves that no superset of its 39 eligible words can be commutatively equivalent to a prefix set (127 places required out of $\binom{9}{4} = 126$), proves complete irreducibility in $\mathbb{Z}[a, b]$ of both degree-10 factors $p$ and $q$ of $(1 - \overline{C})/(1 - a - b)$, verifies the probability-line identities and failure of positive factorization, proves synchronization directly via the zero-straddle pair $(\mathtt{aabaaa}, \mathtt{baba})$, and proves Corollary 3 on unbounded counts and magnitudes of negative quotient coefficients.

[Challenge.lean](Challenge.lean) defines the mathematical vocabulary, the explicit construction from Section 3, and all 10 headline statements using only Lean core and Mathlib imports. Its 10 theorem bodies are deliberate proof holes for Comparator. [Solution.lean](Solution.lean) proves all 10 corresponding statements unconditionally using the proof library in [CommutativeEquivalenceCounterexample/](CommutativeEquivalenceCounterexample/). [Claim map](verification/CLAIM_MAP.md) · [Verification receipt](verification/VERIFICATION.md)

## Build and verify

Run these commands from this project directory in a fresh checkout. The only external build dependencies are the pinned Lean toolchain (`v4.37.1`), Mathlib (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), and its pinned public dependencies in `lake-manifest.json`. Linux with `bubblewrap` and working user namespaces is needed for the source-mode Comparator check.

```sh
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
```

The project builds Mathlib from source when its cache is unavailable. A compatible dependency cache can save time. The independent kernels come with the pinned Lean toolchain.

## Provenance and submission

The source report describes the AI-generated mathematics and model-assisted review. [formalization.yaml](formalization.yaml) records that provenance, the scope of this formalization, and its verification status. Independent human expert review is unrecorded.

The human project credit and responsible maintainer are `egilburg`, recorded in [formalization.yaml](formalization.yaml).

To check source integrity from the project directory, run
`sha256sum -c verification/PROOF_SHA256SUMS`. To check the mathematical
statements separately, run `LAKE_ARTIFACT_CACHE=false lake build Challenge`.
The [claim map](verification/CLAIM_MAP.md) lists the ten statements and
the limits of formal verification.

The project-created material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
