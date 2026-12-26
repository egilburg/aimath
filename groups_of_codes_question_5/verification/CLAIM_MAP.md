# Statement correspondence with the report

This project formalizes the **100% unconditional scope** of *Groups of codes: Local degree and the Frobenius question* ([public r1](https://github.com/egilburg/aimath/blob/6051350feba02c0a2a91b1dccac71431d7454ae3/groups_of_codes_question_5/groups_of_codes_question_5.pdf) / [edition r2](https://github.com/egilburg/aimath/tree/groups_of_codes_question_5-r2/groups_of_codes_question_5), 26 December 2026), answering Questions 5b and 5c of Berstel–Perrin–Reutenauer, *Codes and Automata* (p. 592). All 8 headline Comparator targets in `Challenge.lean` / `Solution.lean` are proved unconditionally with zero custom axioms.

Because Section 1 of the compiled PDF is the document status and AI disclosure, the mathematical sections are numbered **Sections 2–10** in the PDF (one higher than the internal `section_5` / `section_6` / `section_9` prefixes in three Lean declaration names).

## Comparator targets (`GroupsOfCodesQuestion5Palomar`)

| Written claim (rendered PDF sections) | Comparator target (`GroupsOfCodesQuestion5Palomar`) | Source declaration (`GroupsOfCodesQuestion5`) |
| --- | --- | --- |
| Section 3 (The sharp local degree bound — action on `Fix(e)`): finiteness of `Q` and `Fix(e)`, faithful permutation action of `H_e` on `Fix(e)`, subgroup `G_e` | `local_group_faithful_action` | `local_group_faithful_action_thm` (`AutomatonBasics.lean`) |
| Theorem A (5b), Sections 2–4: `\|Fix(e)\| ≤ max(0, \|X\| - 1)` when `φ⁻¹(H_e)` is non-cyclic | `theorem_A_local_degree_bound` | `theorem_A_local_degree_bound_thm` (`LocalDegreeBound.lean`) |
| Theorem A (5b), Section 3: empty-code failure (`0 > -1`) and binary equality for every `n : ℕ` | `theorem_A_empty_code_and_small_sharpness` | `theorem_A_empty_code_and_small_sharpness_thm` (`Sharpness5b.lean`) |
| Section 5 (Equality for larger codes): explicit `(d + 1)`-word binary non-prefix non-suffix sharpness code `X_d` (`d ≥ 2`) attaining `\|Fix(e)\| = d` on the flower automaton | `theorem_A_explicit_sharpness_family` | `theorem_A_explicit_sharpness_family_thm` (`Sharpness5b.lean`) |
| Section 6 (The global group of a prefix code): flower trimness, nonemptiness of `φ(w)`, idempotent relation rank `\|Fix(e)\|`, existence of minimum-rank idempotent and minimum decoder image, and `G_e ≅ G(X)` | `section_5_flower_decoder_identification` | `section_5_flower_decoder_identification_thm` (`PrefixDecoder.lean`) |
| Section 7 (Reducing the decoder to cyclic coordinates): Kraft–McMillan inequality `∑ q^{-\|x\|} ≤ 1` and maximality criterion for equality | `section_6_kraft_mcmillan_maximality` | `section_6_kraft_mcmillan_maximality_thm` (`PrefixDecoder.lean`) |
| Theorem B (5c), Sections 6–10: no finite maximal prefix code has a Frobenius global group `G(X)` of degree `d ≥ 4` (decoder or flower), ruling out `D_5` | `theorem_B_no_frobenius_group_ge_four` | `theorem_B_no_frobenius_group_ge_four_thm` (`FrobeniusExclusion.lean`) |
| Section 10, p. 8 (Sharpness at degree three): explicit 9-word binary maximal bifix code realizing `S_3` as a Frobenius group of degree 3 | `section_9_degree_three_sharpness` | `section_9_degree_three_sharpness_thm` (`FrobeniusExclusion.lean`) |

## Audited internal supporting lemmas (`Audit.lean`)

| Written step / lemma (rendered PDF sections) | Declaration (`GroupsOfCodesQuestion5`) | Module |
| --- | --- | --- |
| Sections 2 & 5: flower automaton of a code is trim and unambiguous for `X*` | `flowerAutomaton_isTrimUnambiguousFor` | `AutomatonBasics.lean` |
| Section 3: Lyndon–Schützenberger common root and earliest least rotation of `U^∞` (`2L ≤ p < 4L`, no equal adjacent blocks of length `0 < h ≤ L`) | `comm_exists_common_root`, `exists_earliest_least_rotation` | `WordPeriodicity.lean` |
| Section 4: affine monoid-algebra boundary telescoping `∑_x P_{ix}(W)(1 - [x]) = (1 - [W])[r_i]` (eq. (1)) | `telescoping_boundaries` | `LocalDegreeBound.lean` |
| Section 5: explicit flower idempotent `e = φ(u^d)` on `X_d` with non-cyclic `φ⁻¹(H_e)` (proved internally via `e ∘ φ(v^d) ∘ e = e`) and `\|Fix(e)\| = d` | `sharpCode_flower_idempotent_explicit` | `Sharpness5b.lean` |
| Sections 6–7: permutation-isomorphism across all minimum images and across all minimum-rank idempotents | `isPermIso_minImages`, `isPermIso_minRankIdempotents` | `PrefixDecoder.lean` |
| Section 7: cyclic order from each letter on the reduced minimal decoder (`k = d`) | `DetAuto.letter_cycle_len_eq_d` | `ReducedDecoder.lean` |
| Section 8: cycle alignment identity `h_a(L_x) = x` | `DetAuto.MinFrobCtx.cycle_alignment` | `CycleAlignment.lean` |
| Sections 9–10: nonexistence of a minimal Frobenius counterexample (`d = 5`, predecessor period, first-entry sum contradiction) | `DetAuto.MinFrobCtx.not_exists_minFrobCtx` | `FrobeniusExclusion.lean` |
| Sections 6 & 10: `D_5` on `ZMod 5` is a Frobenius action | `dihedral5_isFrobeniusAction` | `FrobeniusExclusion.lean` |

## Statement conventions and scope notes

- **Alphabets and binary encodings**: General theorems quantify over arbitrary alphabet types `α : Type*` (with `[Fintype α] [Nonempty α] [DecidableEq α]` where required by finite maximal prefix codes and Kraft–McMillan). Explicit binary constructions (`sharpCode`, `degreeThreeBifixCode`, and empty/small examples) use `Fin 2` (`0 = a`, `1 = b`), avoiding `String` and `Char` primitives.
- **Unambiguous relation rank**: `HasUnambigFactorization R r` directly formalizes a factorization `R = P ∘ S` through `Fin r` with a unique intermediate witness for every related pair, matching Section 6 verbatim.
- **Exact flower idempotent in Section 5**: `sharpCode_flower_idempotent_explicit` proves that `e = φ(u^d)` (with `u = a b^{d-1}`) is already idempotent on the flower automaton of `X_d`, directly witnessing the existential in `theorem_A_explicit_sharpness_family`.
- **Question 5a**: As recorded in Section 2 of the report, Question 5a was withdrawn by Berstel–Perrin–Reutenauer in 2025 citing Yun Liu's counterexample; this formalization covers the two new positive/negative theorems of the report (Theorems A and B, Sections 2–10).
