# Claim map: *A sharp four-word obstruction to positive code completion*

This Lean `v4.37.1` project formalizes the local claims of public revision `r2`
([report PDF](https://github.com/egilburg/aimath/blob/b72b10628653266768f39461797789a2a8a12275/four_word_positive_code_completion/four_word_positive_code_completion.pdf),
13 December 2026) and exports 10 declarations through `Challenge.lean`,
`Solution.lean`, and `comparator.json`.

> **Section-numbering note.** In the rendered PDF, `disclosure.tex` occupies
> Section 1 (*Document status and AI disclosure*), so the mathematical sections
> are numbered Sections 2–5 (*The completion threshold*, *The four-word
> obstruction*, *An ordinary finite maximal completion*, and *Other sharp
> parameters*). The Lean declaration names `section_1_*`–`section_4_*` index
> those four mathematical sections in order.

| Rendered PDF section (topic) | Lean declaration (`FourWordCompletionPalomar.*` in `Solution.lean`) | Underlying library declaration (`FourWordCompletion.*`) | Status |
| --- | --- | --- | --- |
| §2, Theorem 1(i)–(ii) (ordinary completion & universal obstruction) | `theorem_1_main` | `main_theorem` | Proved |
| §2, Theorem 1 (`W` has size 4, is a code, completable & not positive) | `theorem_1_four_word_completable_not_positive` | `fourWord_ncard`, `fourWord_isCode`, `fourWord_completableNotPositive` | Proved |
| §2, Theorem 1(iii) (minimum cardinality 4, **conditional**) | `theorem_1_least_size_four` | `least_size_four` | Proved **conditional on explicit `SmallCodeCompletion A` hypothesis** |
| §2, eq. (2) (positivity iff factorization `1 - C = P(1 - A)S`) | `section_1_is_positive_iff_factorization` | `Series.isPositive_iff_factorization` | Proved |
| §3 (six-letter cut obstruction via `bababa`) | `section_2_local_obstruction` | `local_obstruction` | Proved |
| §4 (Li's 111-word binary completion `C = 1 - Q₀(1 - A)S₀`, Kraft sum 1, `S₀`, `Q₀`) | `section_3_li_completion` | `LiPoly.one_sub_liCode_eq_factorization`, `liCode_isFiniteMaximalCompletion`, `liCode_ncard`, `liCode_length_le`, `exists_liCode_length_eq`, `LiPoly.liCode_kraft`, `LiPoly.S0_characteristic`, `LiPoly.Q0_signs` | Proved (uses adapted MIT code in `FourWordCompletion/Li/`) |
| §4 (alphabet enlargement preserving max length 15) | `section_3_alphabet_enlargement` | `completion_finite`, `fourWord_subset_completion`, `completion_isMaximalCode`, `completion_max_length` | Proved |
| §5 (unary alphabets always have positive completions) | `section_4_two_letters_necessary` | `unary_hasPositiveCompletion`, `two_letters_necessary` | Proved |
| §5 (no nonnegative factorization of `1 - C`) | `section_4_no_nonneg_factorization` | `LiPoly.no_nonneg_factorization` | Proved |
| §5 (consistency of cuts through length 5 with `S = {ε, ba}`, `X = W`) | `section_4_consistent_through_five` | `consistent_through_five` | Proved |

## Key definitions and correspondence notes

- **Alphabets and codes:** Words over `A` are `List A`, languages are `Set (List A)`, and `IsCode X` requires `[] ∉ X` and unique decipherability of arbitrary finite lists of codewords. `IsMaximalCode X` quantifies over arbitrary (possibly infinite) code extensions `Y : Set (List A)`. `concatMap S X P` maps `S × Star X × P → List A` (the middle factor is a word in `X*`, not a chosen parse).
- **Binary encoding:** In `Challenge.lean`, `Solution.lean`, and `FourWordCompletion/Li/`, binary letters `{a, b}` are represented as `Bool` (`false = a`, `true = b`).
- **Explicit external hypothesis in `theorem_1_least_size_four`:** The cited at-most-three-word completion theorem (Theorem 1 of Astra 6.2 / Christophe Cordero, 26 November 2026) is **not** proved inside this package. `theorem_1_least_size_four` takes `(hsmall : SmallCodeCompletion A)` explicitly.
- **Unique identification of Li's binary code `C`:** In `section_3_li_completion` and `section_4_no_nonneg_factorization`, `C` is uniquely pinned by the exact polynomial identity `1 - chr C = polyCoeff polyQ0 ⋆ (1 - A) ⋆ polyCoeff polyS0`, matching the monomial-for-monomial definitions of `R, L, q, E, U, M, S₀, Q₀` in PDF Section 4.
- **Proof routes:** Unique decipherability and maximality of Li's 111-word binary code use Siyuan Li's Sardinas–Patterson and ten-state automaton certificates (adapted under the MIT License in `FourWordCompletion/Li/`), rather than the report's formal series `F` and Kraft-sum maximality proof (though the Kraft sum `p(C) = 1` is also verified directly). Depth-five consistency is verified by kernel decision over the three-letter alphabet `Option Bool` and pulled back along a letter map, rather than by formalizing the coefficient recurrence.
- **Retained library checks and outside scope:** [Audit.lean](../Audit.lean) performs 59 transitive `#print axioms` checks (all 49 original `r2` library checks, including `LiPoly.coeff_C0`, `LiPoly.c0Words_card`, and `LiPoly.coeff_T`, plus all 10 `FourWordCompletionPalomar` Comparator endpoints). The external three-word completion theorem, the cited prescribed-length lower bounds (`4` and `11`), the ancillary `C₀`-expansion identities `V, H`, and `p(D) = 1` for enlarged alphabets remain outside the declared formal coverage.

[Original r2 claim map](https://github.com/egilburg/aimath/blob/b72b10628653266768f39461797789a2a8a12275/four_word_positive_code_completion/verification/CLAIM_MAP.txt)
