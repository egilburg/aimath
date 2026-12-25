# Commutatively prefix powers of finite codes

This Lean 4 project accompanies [the r1 report](https://github.com/egilburg/aimath/tree/commutative_prefix_powers-r1/commutative_prefix_powers) (25 December 2026). It proves all three theorems of the report and the supporting results listed in the [claim map](verification/CLAIM_MAP.md), disproving de Luca's Conjectures 2 and 3 on a binary alphabet and answering Carpi and D'Alessandro's question even on two letters:

- **Theorem 1 (Sections 3–6):** Over `{a, b, z}`, there exists a 342-word incomplete code `X` of maximum word length `18` such that for every integer `r ≥ 1`, `X^r` is not commutatively equivalent to any prefix code. Specifically, the prefix-tree excess at letter counts `(8r - 2, 3r, 1)` equals `-1` for every `r ≥ 1`, and every ternary code `Z ⊇ X` also fails at every positive power. The exact coefficient is asserted for `X`.
- **Prefix-tree criterion (Section 5):** Over any finite alphabet, a finite set `W` of nonempty words is commutatively equivalent to a prefix code if and only if every coefficient of `(1 - W) / (1 - ∑_{a ∈ A} a)` is nonnegative.
- **Uniform right-part comparison (Section 6):** Replacing the exceptional right part `S` after the empty left word by `R` gives a 331-word code `X₀` that is already commutatively prefix (hence every positive power `X₀^r` is commutatively prefix).
- **Theorem 2 (Section 7):** Disproving de Luca's Conjecture 2, there exists a 307-word complete maximal binary code `E` of maximum word length `21` (satisfying Kraft equality `∑_{w ∈ E} 2^(21 - |w|) = 2^21`) that is not commutatively prefix (deficit `-1` at `(5, 4)`), while its square `E^2` is commutatively prefix.
- **Theorem 3 (Sections 8–10):** Disproving de Luca's Conjecture 3 and answering Carpi and D'Alessandro even on two letters:
  - Over `{a, b, z}`, there exists a 4,213-word complete maximal code `Z = 1 + L(A - 1)K` of maximum length `32` (Kraft equality `∑_{w ∈ Z} 3^(32 - |w|) = 3^32`, `zz ∈ Z`) with prefix-tree excess `-1` at `(8r - 2, 3r, 1)` for every `r ≥ 1`, so no positive power `Z^r` is commutatively prefix.
  - Over `{x, y}`, pair substitution (`a ↦ xx`, `b ↦ yy`, `z ↦ {xy, yx}`) produces a 100,993-word complete maximal binary code `W` of maximum length `64` (Kraft equality `∑_{w ∈ W} 2^(64 - |w|) = 2^64`) with prefix-tree excess `-2` at `(16r - 3, 6r + 1)` for every `r ≥ 1`, so no positive power `W^r` is commutatively prefix.
- **Larger alphabets and the unary case (Section 10):** Every finite alphabet of size `≥ 2` admits a finite complete maximal code with no commutatively prefix positive power; on a one-letter alphabet (`|A| = 1`), every finite complete code is a singleton and is already a prefix code.

[Challenge.lean](Challenge.lean) defines the mathematical vocabulary and all 10 headline statements using only Mathlib imports; its theorem bodies are deliberate proof holes for Comparator. [Solution.lean](Solution.lean) proves all 10 corresponding statements unconditionally from [CommutativePrefixPowers/](CommutativePrefixPowers/) with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`. [Claim map](verification/CLAIM_MAP.md) · [Verification and port notes](verification/PORT.md)

## Build and verify

Run these commands from this project directory in a fresh checkout. The only external build dependencies are the pinned Lean toolchain (`leanprover/lean4:v4.37.1`), Mathlib (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), and its pinned public dependencies in [lake-manifest.json](lake-manifest.json). Linux with `bubblewrap` and working user namespaces is required for the source-mode Comparator check.

```sh
LAKE_ARTIFACT_CACHE=false lake build Challenge
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
```

The project builds Mathlib from source when its cache is unavailable; running `lake exe cache get` before building downloads compatible precompiled Mathlib artifacts. The independent kernels are bundled with the pinned Lean toolchain.

## Provenance and submission

This is a Lean 4.37.1 module-system formalization of the r1 report. The source report describes the AI-generated mathematics, prior constructions adapted from Siyuan Li (2026) and the revision-2 binary counterexample report (2026), and the model-assisted cross-checking. [formalization.yaml](formalization.yaml) records that provenance, source relationships, and proof scope. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are `egilburg`, recorded in [formalization.yaml](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit on [aimath (`lean` branch)](https://github.com/egilburg/aimath/tree/lean) with project path `commutative_prefix_powers` and Comparator path `commutative_prefix_powers/comparator.json`.
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
· [Submission form](https://submit.palomar-registry.org/)

The project-created material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
