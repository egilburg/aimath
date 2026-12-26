# Groups of codes: Local degree and the Frobenius question

The [current report (r2)](https://github.com/egilburg/aimath/tree/groups_of_codes_question_5-r2/groups_of_codes_question_5) presents the results verified here. The formalization was developed against [the r1 report](https://github.com/egilburg/aimath/blob/6051350feba02c0a2a91b1dccac71431d7454ae3/groups_of_codes_question_5/groups_of_codes_question_5.pdf), answering Questions 5b and 5c of Berstel–Perrin–Reutenauer, *Codes and Automata* (p. 592). Every theorem in this project is proved **100% unconditionally** with zero `sorry`s in the solution or library and zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`).

The project formalizes (with PDF section numbers after the Section 1 disclosure):
- **Section 3 (Faithful local action)**: for any finite code `X`, any trim unambiguous one-root automaton `A` for `X*`, and any idempotent `e` in its transition monoid, the state space and `Fix(e)` are finite, `H_e` restricts faithfully to permutations of `Fix(e)`, and `G_e` is a subgroup of `Equiv.Perm (Fix(e))` (`local_group_faithful_action`).
- **Theorem A (Question 5b — sharp upper bound, Sections 2–4)**: whenever `φ⁻¹(H_e)` is not contained in the powers of a single word, `|Fix(e)| ≤ max(0, |X| - 1)` (`theorem_A_local_degree_bound`).
- **Theorem A (Question 5b — empty-code failure and binary sharpness for all `n`, Section 3)**: the empty code (`n = 0`) attains degree `0 > -1` with non-cyclic `φ⁻¹(H_0)` over `Fin 2`, and for every `n : ℕ` a finite binary code of size `n` attains `|Fix(e)| = max(0, n - 1)` on its flower automaton (`theorem_A_empty_code_and_small_sharpness`).
- **Section 5 (Explicit binary sharpness family `X_d`)**: for every `d ≥ 2`, the explicit `(d + 1)`-word binary code `X_d = {a, ab^d a} ∪ {b^i a b^(d-i) : 1 ≤ i < d}` is neither prefix nor suffix and attains `|Fix(e)| = d` with non-cyclic `φ⁻¹(H_e)` on its flower automaton (`theorem_A_explicit_sharpness_family`, via the explicit flower idempotent `e = φ(u^d)`).
- **Section 6 (Flower vs. proper-prefix decoder identification)**: for any finite maximal prefix code `X` over a finite nonempty alphabet, no word induces the empty flower relation, every flower idempotent has unambiguous relation rank `|Fix(e)|`, minimum-rank flower idempotents and minimum-rank decoder images exist, and every minimum-rank flower group `G_e` is permutation-isomorphic to the decoder group `G(X)` (`section_5_flower_decoder_identification`).
- **Section 7 (Kraft–McMillan inequality and maximality criterion)**: for any finite code `X` over a `q`-letter alphabet, `∑_{x ∈ X} q^{-|x|} ≤ 1`, and equality implies `X` is maximal among all codes (`section_6_kraft_mcmillan_maximality`).
- **Theorem B (Question 5c — Frobenius exclusion for degree `d ≥ 4`, Sections 6–10)**: no finite maximal prefix code has a Frobenius global group `G(X)` of degree `d ≥ 4` (on its proper-prefix decoder or its flower automaton), ruling out `D_5` on five points (`theorem_B_no_frobenius_group_ge_four`).
- **Section 10, p. 8 (Sharpness at degree three)**: the explicit 9-word binary code `{ab, aaa, aaba, aabb, baa, baba, babb, bba, bbb}` is a maximal bifix code (maximal among all codes) realizing the Frobenius action of `S_3` on three points (`section_9_degree_three_sharpness`).

[Challenge.lean](Challenge.lean) defines the statements and their unfolded mathematical vocabulary using only Mathlib imports. Its 8 theorem bodies are deliberate holes for Comparator. [Solution.lean](Solution.lean) proves all 8 corresponding statements unconditionally using the proof development in [GroupsOfCodesQuestion5/](GroupsOfCodesQuestion5/). [Claim map](verification/CLAIM_MAP.md) · [Port and verification](verification/PORT.md)

## Build and verify

Run these commands from this project directory in a fresh checkout of [aimath](https://github.com/egilburg/aimath/tree/lean). The only external build dependencies are the pinned Lean toolchain (`v4.37.1`), Mathlib (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), and its pinned public dependencies in [lake-manifest.json](lake-manifest.json). Linux with `bubblewrap` and working user namespaces is needed for the source-mode Comparator check.

```sh
LAKE_ARTIFACT_CACHE=false lake build Challenge
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
```

The project builds Mathlib from source when its cache is unavailable. A compatible dependency cache can save time. The independent kernels come with the pinned Lean toolchain.

## Provenance and submission

This standalone project formalizes the complete Question 5b and 5c report directly in the Lean `v4.37.1` module system. The source report describes the AI-generated mathematics and the model-assisted review. [formalization.yaml](formalization.yaml) records that provenance and the scope of this proof. An independent human expert review has yet to be recorded.

The default human project byline and responsible maintainer are `egilburg`, recorded in the [project metadata](formalization.yaml).

**Palomar submission.** Use the canonical public proof commit on `egilburg/aimath` with project path `groups_of_codes_question_5` and Comparator path `groups_of_codes_question_5/comparator.json`. [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) · [Submission form](https://submit.palomar-registry.org/)

The project-created material is licensed under [CC BY 4.0](LICENSE.txt). [Third-party notices](THIRD_PARTY_NOTICES.txt)
