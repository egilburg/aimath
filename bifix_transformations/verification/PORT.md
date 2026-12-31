# Verification of the eight statements

[Report r3](https://github.com/egilburg/aimath/tree/bifix_transformations-r3/bifix_transformations) · [Correspondence](CLAIM_MAP.md) · [Reproduction commands](../README.md#verification-commands)

The statements originate in *Generating bifix codes in recurrent languages*, Draft 2, 31 December 2026. The [preceding public edition](https://github.com/egilburg/aimath/tree/bifix_transformations-r2/bifix_transformations) contains the written argument. Edition r3 clarifies the scope of the degree and cost statements and links this project. This edition reuses the original verification. All Lean sources, including comments, and the build, audit and comparison inputs are unchanged. The reader documentation and checksums reflect r3.

## What was checked on 31 December 2026

The local checks ran on Linux x86-64 with Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and the dependencies in [lake-manifest.json](../lake-manifest.json). The recorded checks used the pinned dependencies. Both builds began with an empty project build directory and the Lake artifact cache disabled.

- The Mathlib-only statement file built in isolation. The eight deliberate theorem holes in `Challenge.lean` account for the warnings.
- The full project built with no warnings outside that file. `Solution.lean` imports the proof library independently of `Challenge.lean`.
- The transitive axiom audit with warnings treated as errors checked the eight named theorems and 40 supporting declarations. Every reported axiom belongs to `propext`, `Classical.choice` or `Quot.sound`.
- `lake comparator --paranoid` compared the eight names in [comparator.json](../comparator.json) in the sandboxed comparison. Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default accepted the solution.

The checks rely on the Lean toolchain, trusted imports, pinned dependencies and the comparison software. The statement file and solution use matching mathematical definitions. Binder names can differ. The comparison checks the statements against the proofs. Correspondence to the report was reviewed separately by AI. No human expert review is recorded.

## Interpretation of the bound in §8

The comments on `targetMoveSeqWithCost` in [the definitions](../BifixTransformations/Defs.lean#L620-L622) and [the statement file](../Challenge.lean#L622-L624) describe the counter as counting all traversals. That description is too broad. The same qualification applies to “faithful step-counting” in [the theorem comment](../Challenge.lean#L774).

For a promised target listed as `TL`, the first projection of `targetMoveSeqWithCost TL` equals `targetMoveSeqC TL`. Its second projection is at most `128 * (totalLen TL + 1) ^ 9`. Each is an assertion of `effective_algorithm_and_potential`.

For example, when the word and pivot both have length k, no strict internal offset succeeds. The offset loop charges k + 1. A direct implementation that recomputes lengths at each positive offset can visit 2k(k − 1) list nodes just to evaluate those guards. The proof therefore gives a bound on the defined cost. It does not supply an instruction count or a runtime guarantee for a specific implementation.
