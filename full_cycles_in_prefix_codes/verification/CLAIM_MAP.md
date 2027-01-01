# Claim Map: `full_cycles_in_prefix_codes`

Maps every mathematical claim in *Full cycles in the groups of finite maximal codes*
(public report `r2`, 31 December 2026) to the formal declarations in this Lean
`v4.37.1` package. All 14 Comparator endpoints live in `Challenge.lean` /
`Solution.lean` under namespace `FullCyclesInPrefixCodesPalomar`, and all 39 key
internal declarations are audited in `Audit.lean`.

## Headline Comparator Endpoints (14)

| Report Section / Claim | Comparator Target (`FullCyclesInPrefixCodesPalomar.*`) | Primary Proof Module |
|---|---|---|
| §3.3 Bifix letter order equals degree (`m = d`) | `bifix_letter_order_eq_degree` | `FlowerAutomaton.lean` |
| §3.3 Prefix letter order `m = d` gives a full cycle | `prefix_letter_order_eq_degree_hasFullCycle` | `FlowerAutomaton.lean` |
| §8.1 Letter-order lower bound `m ≥ 2d` for arbitrary finite maximal codes without a full cycle (`d ∣ m` proved internally via Eq. (3)) | `arbitrary_code_letter_order_ge_two_mul_degree` | `FlowerAutomaton.lean`, `LetterOrderBound.lean` |
| §§4–7, §13 Degree-6 binary prefix codes (`k = 3`: solvable order 36, indecomposable `Alt_6`, indecomposable `Sym_6`) | `base_k3_code_groups` | `BaseConstruction.lean`, `BaseGroup.lean`, `BaseIndecomp.lean` |
| §§4–7, §13 Infinite odd-`k` family (`k ≥ 3`, degree `2k`: even block stabilizer `(k!)^2`, indecomposable `Alt_{2k}`, indecomposable `Sym_{2k}`) | `base_family_groups` | `BaseConstruction.lean`, `BaseGroup.lean`, `BaseIndecomp.lean` |
| §7 General bounds without a full cycle (`|G| ≤ d!/2`, not `(d - 1)`-transitive) | `general_no_full_cycle_bounds` | `ThreeCycleGen.lean` |
| §8 Degree 4 Theorem for arbitrary finite maximal codes | `degree_four_hasFullCycle` | `DegreeFour.lean`, `FlowerAutomaton.lean`, `MainCorollaries.lean` |
| §§4–8 Least degree `6` for absence of a full cycle (with or without primitivity) | `least_degree_six` | `ThreeCycleGen.lean`, `DegreeFour.lean`, `BaseGroup.lean`, `MainCorollaries.lean` |
| §9 Condition (4) for all finite maximal prefix codes and whenever `m / d` is prime | `condition_four_criteria` | `LetterOrderBound.lean`, `FlowerAutomaton.lean`, `MainCorollaries.lean` |
| §§8, 10 Primitive solvable normal subgroup theorem under Condition (4) (all degrees including `d = 4`) | `primitive_solvable_normal_code_hasFullCycle` | `AffineCondition.lean`, `DegreeFour.lean`, `MainCorollaries.lean` |
| §11 Degree-6 classification under Condition (4) (only `evenStabTwoTriples` and `Alt_6`) | `degree_six_classification_cond4` | `DegreeSixClass.lean` |
| §11 Unconditional degree-6 classification for all finite maximal prefix codes | `degree_six_prefix_code_classification` | `DegreeSixClass.lean`, `MainCorollaries.lean` |
| §§12–13 Indecomposable `Alt_d` binary prefix codes for every even non-power-of-two `d ≥ 6` | `even_non_pow_two_alternating_indecomposable` | `DegreeMultiply.lean`, `Indecomposability.lean`, `ExpandedIndecomp.lean` |
| §14 Degree-10 binary prefix code (`74` states, `22` minimal images, `Alt_{10}`, `m_a = m_b = 20 = 2d`) | `alt10_simultaneous_equality` | `Alternating10.lean`, `MainCorollaries.lean` |

## Additional Audited Internal Theorems (39 in `Audit.lean`)

- **§§2–3 Foundations:** `flowerAutomaton_trim`, `flowerAutomaton_recognizes`,
  `flowerAutomaton_unambiguous`, `isComplete_of_isMaximalCode`,
  `flower_doubleCyclicFactorization`, `isCodeGroupOf_firstReturns`,
  `firstReturns_isFiniteMaximalPrefixCode`, `eq_one_suffix_cond`.
- **§§4–7 Base Family:** `baseDFA_isFiniteMaximalPrefixCode`,
  `baseDFA_letter_orders`, `baseDFA_minImage_F`,
  `base_group_eq_partition_stab`, `base_k3_group_solvable_order_36`,
  `simple_group_eq_alternating`, `symm_group_eq_symmetric`.
- **§§8–11 Degree 4, Condition (4), Solvable Normal Subgroups, Degree 6:**
  `degree_four_no_doubleCyclicFactorization`, `affine_test_mod_vP_succ`,
  `primitive_solvable_normal_hasFullCycle`, `no_three_pairs_of_cond4`,
  `not_pgl2_5_cond4`, `two_triples_eq_evenStabTwoTriples`,
  `primitive_six_no_cycle_eq_alt`, `degree_six_classification`.
- **§§12–13 Degree Multiplication & Indecomposability:**
  `expandedDFA_isFiniteMaximalPrefixCode`, `expandedDFA_letter_orders`,
  `expandedDFA_minImage_E`, `expanded_group_eq_alternating`,
  `expanded_isCodeGroupOf`, `prefix_decompose_dichotomy`,
  `indecomposable_of_witness`, `base_simple_indecomposable`,
  `base_symm_indecomposable`, `expanded_indecomposable`.
- **§14 Explicit Degree-10 Example (`alternating10.csv`):**
  `alt10DFA_eventuallyReturns`, `alt10_accessible`, `alt10_letter_orders`,
  `alt10_isMinImage`, `alt10_group_eq_alternating`, `alt10_simultaneous_equality`.

## Statement and Scope Notes

- **`IsLetterOrder` uniqueness:** `IsLetterOrder X a m := 0 < m ∧ List.replicate m a ∈ X`
  does not state minimality explicitly, because `IsCode X` forces uniqueness
  (`a^{m₁ m₂}` would otherwise have two factorizations).
- **DFA-level prefix-code criteria:** `condition_four_criteria` part (a) and
  `degree_six_prefix_code_classification` are stated on complete DFAs via
  `firstReturns M` and `dfaPermSet M D`, equivalent to arbitrary finite maximal
  prefix codes via the literal automaton (`prefixDFA` in `Indecomposability.lean`).
- **Prefix-code indecomposability:** `IsIndecomposablePrefixCode X` rules out
  nontrivial decompositions `X = Y ∘ Z` where both `Y` and `Z = Set.range φ` are
  finite maximal prefix codes, `Y` uses every letter of `β`, and both factors
  contain a word of length `≥ 2`. Quantifying `β : Type` loses no generality
  over any `α : Type*` because `Set.range φ` is finite.
- **Degree `0` and `1`:** `least_degree_six` handles `|Ω| = 0` vacuously and
  `|Ω| = 1` via the identity permutation (`g = 1`), matching §8 of the report.
- **Descriptive table metadata:** Minimal-automaton sizes (`73, 70, 73` for
  `k = 3`), word counts (`37 990, 48 406, 41 126`), and `alternating10`'s `22`
  minimal images and max acyclic path length `26` are checked by `check_tables.py`
  rather than exposed as Comparator conjuncts. All 74 states of
  `alternating10.csv` are encoded in `Alternating10.lean` and matched
  state-for-state against the CSV.

## Explicit Non-Claims and Open Questions

- **Not claimed:** classification of transitive degree-`6` groups without a
  `6`-cycle for arbitrary finite maximal codes not satisfying Condition (4).
- **Open:** realizing `Alt_d` (or another counterexample) for powers of two
  `d = 2^r ≥ 8`.
- **Not claimed:** global minimality of word count, length, or state count for
  the degree-`10` simultaneous-equality example, or minimum degree for
  simultaneous equality `m_a = m_b = 2d`.
- **Not claimed:** independent human expert signoff.
