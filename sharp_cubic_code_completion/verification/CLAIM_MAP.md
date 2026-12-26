# Claim Map: `sharp_cubic_code_completion` (r5)

All 19 Palomar Comparator endpoints live in namespace
`SharpCubicCodeCompletionPalomar` (`Challenge.lean` / `Solution.lean`) and are
listed in `comparator.json`. All 101 declarations (19 Comparator endpoints +
78 original `r4` `Audit.lean` declarations + 4 `ReviewChecks.lean`
declarations) are checked by `Audit.lean` with `-DwarningAsError=true` and
use only axioms from `{propext, Classical.choice, Quot.sound}`.

## 19 Comparator Endpoints

| Manuscript / Source Claim | Comparator Endpoint (`SharpCubicCodeCompletionPalomar.*`) | Library Proof (`SharpCubicCodeCompletion.*` / `ComplexityFMCInclusion.*`) | Scope & Notes |
|---|---|---|---|
| **Theorem 1** (`thm:order`, cap 3) | `theorem_1_order_bound` | `thm_order` (`TransportOrder.lean`) | Every finite `X` with a cap-3 completion over any finite alphabet `A` has one of pure order `1 ≤ n ≤ 2H`. |
| **Theorem 1** (`thm:order`, cap 2) | `theorem_1_order_bound_cap2` | `thm_order_cap2` (`TransportOrder.lean`) | Same `1 ≤ n ≤ 2H` pure-order bound at cap 2. |
| **Theorem 1 sharpness** (cap 2, multiword) | `theorem_1_sharp_cap2_multiword` | `sharp_cap2_multiword_order_2H` (`TransportOrder.lean`) | For `H ≥ 1`, `{a^H bb, bb a^{H-1}}` has a cap-2 completion of order `2H`, and for `H ≥ 2` none of smaller order `n < 2H`. (Extra cap-2 result from `TransportOrder.lean`.) |
| **Theorem 1** (`thm:order`, finite witness extraction) | `theorem_1_decidable_reconstruct` | `solveCap3`, `thm_order_decidable_reconstruct` (`Cap3Decidability.lean`) | In `Challenge.lean`, states finite-witness existence in `Prop` (without a `Computable` predicate). The proof uses `solveCap3`. Part B checks both solvers’ soundness and success criteria, and `decidable_hasCapCompletion3`. |
| **Theorem 2** (`thm:single`) | `theorem_2_singleton_classification` | `Review.paper_singleton_classification` (`ReviewChecks.lean`), `thm_single` (`SharpCubicCodeCompletion.lean`), `thm_single_sharp_2H` (`Singletons.lean`) | Exact biconditional `¬ HasCapCompletion a 3 {w} ↔ SymmetricObstruction a w`, minimum cap 4, nonexceptional bound `n ≤ H + 1`, asymmetric bounds `i + j + 1 ≤ n ≤ 2 max(i, j)`, and sharp `2H` family for all `H ≥ 1` and `β, δ ≠ a`. |
| **Theorem 2 sharpness** (`H = 1`) | `theorem_2_sharp_at_height_one` | `Review.sharp_at_height_one` (`ReviewChecks.lean`) | Binary singleton `abbab` admits a cap-3 completion of pure order 2 and none of order `< 2`. |
| **Theorem 3** (`thm:complexity`, cap 2 decision) | `theorem_3_cap2_inP` | `Review.paper_cap2_inP` (`ReviewChecks.lean`), `cap2_inP` (`Cap2PolyTime.lean`) | Variable-alphabet cap-2 decision is in `P` on both nonempty alphabets (`paperCapLanguage 2`) and the total encoding (`totalCapLanguage 2`). |
| **Theorem 3** (`thm:complexity`, cap 2 reconstruction) | `theorem_3_cap2_reconstruct_polyTime` | `tm2Cap2Reconstruct`, `cap2_reconstruct_polyTime`, `cap2_reconstruct_sound` (`Cap2PolyTime.lean`) | Explicit `FinTM2` polynomial-time reconstructor outputting a valid finite maximal cap-2 completion with pure word `a^n` (`1 ≤ n ≤ 2H`) on every YES instance (`A_size ≥ 1`). |
| **Theorem 3** (`thm:complexity`, cap 3 NP-completeness) | `theorem_3_varAlphaCap3_npComplete` | `Review.paper_cap3_npComplete` (`ReviewChecks.lean`), `varAlphaCap3_npComplete` (`VarAlphaCap3NP.lean`) | Unconditional `FinTM2` NP-completeness of variable-alphabet cap-3 completion on both `paperCapLanguage 3` and `totalCapLanguage 3`. |
| **Theorem 3 certificate bound** (Section 7) | `theorem_3_cap3_certificate_bound` | `card_cap3_words_le_fin` (`VarAlphaCap3NP.lean`) | Words over `Fin A_size` (`A_size ≥ 1`) with `≤ 3` markers and max `a`-run `≤ R` number at most `∑_{j=0}^3 (A_size - 1)^j (R + 1)^{j+1}`. |
| **Lemma 4** (`lem:structure`) | `lemma_4_balanced_positivity_and_orientation` | `lem_structure` (`CubicStructure.lean`) | Every finite maximal cap-3 code over finite `A` admits a normalized characteristic factorization `C - 1 = P (A - 1) Q` with `nonADeg P + nonADeg Q ≤ 2` and interval slice factorization `P₀ * Q₀ = [n]`. Note: `eq_gap_layers` is audited in `Audit.lean` Part B; reversal/swap orientation for balanced factorizations is exposed in `lemma_6_balanced_chart_complete`. |
| **Lemma 5** (`lem:unary-row`) | `lemma_5_unary_row_criterion` | `lem_unary_row`, `solveUnaryRow_sound` (`UnarySolver.lean`) | States equivalence between existence of a finite unary row solution `(Y, P₁)` and existence of a nodup list solution with bounded `Y`. Part B checks `lem_unary_row` and `solveUnaryRow_sound` for the executable procedure. |
| **Lemma 6** (`lem:chart`, soundness) | `lemma_6_balanced_chart_sound` | `BalancedChart.toCubicCompletion` (`BalancedCharts.lean`) | Every `BalancedChartData` yields a finite maximal cap-3 code containing `a^order` and realizing the factorization with matching `(order, P₀, Q₀)`. The stronger `cf.P = bc.toPFinset ∧ cf.Q = bc.toQFinset` equalities are proved in `BalancedChart.toCubicCompletion` and audited in `Audit.lean` Part B. |
| **Lemma 6** (`lem:chart`, completeness) | `lemma_6_balanced_chart_complete` | `lem_chart` (`BalancedCharts.lean`) | Every balanced normalized cubic factorization arises (up to word reversal and swapping `P₀`/`Q₀`) from a `BalancedChartData` realizing `C` (or `reverse '' C`). |
| **Lemma 6 worked example** | `lemma_6_worked_chart_example` | `worked_chart_aabb_aabbb_bb`, `worked_chart_no_unary_cap3` (`BalancedCharts.lean`) | `{aabb, aabbb, bb}` admits a cap-3 completion of order 3, none of order `≤ 2`, no cap-2 completion, and forces both factors in any cubic factorization to have marker degree 1. |
| **Proposition 7** (`prop:runs`) | `proposition_7_runs_cutoff` | `prop_runs_card_bound` (`RunsCutoff.lean`) | Any feasible cap-3 input at pure order `n` has a finite maximal cap-3 completion at order `n` with all `a`-runs `≤ R = 2H + 2n² + 8n + 1` and all word lengths `≤ 4R + 3` (stated without restricting to balanced presentations). |
| **Theorem 8** (`thm:cubic-hardness`, unconditional binary) | `theorem_8_binary_cap3_npComplete` | `binaryCap3_npComplete` (`Cap3Hardness.lean`) | Unconditional `FinTM2` NP-completeness of `BinaryCap3Language`. |
| **Theorem 8** (`thm:cubic-hardness`, UD `{2, 3}`-marker promise) | `theorem_8_binary_cap3_ud_markers23_npComplete` | `binaryCap3UDMarkers23_npComplete`, `graph3Colorable_to_binaryCap3UDMarkers23`, `graphToCap3Map_promises` (`Cap3Hardness.lean`) | Unconditional `FinTM2` NP-completeness of `BinaryCap3UDMarkers23Language` together with a polynomial-time reduction from `Graph3ColorableLanguage` whose outputs are unconditionally UD binary dictionaries with 2 or 3 markers per word. |
| **Complexity foundation** (`FinTM2` Cook–Levin) | `graph3Colorable_npComplete` | `ComplexityFMCInclusion.graph3Colorable_npComplete` (`SourceHardness.lean`, `CookLevinCNF.lean`) | Unconditional NP-completeness of the exact encoded `Graph3ColorableLanguage` under the finite-alphabet `Turing.FinTM2` verifier model. |

## Additional Audited Original Declarations (`Audit.lean`)

- **Part B (78 declarations):** All 78 original `r4` `Audit.lean` declarations in
  `SharpCubicCodeCompletion`, including `solveCap3_sound`, `solveCap3_isSome_iff`,
  `solveCap3Alpha_sound`, `solveCap3Alpha_isSome_iff`,
  `decidable_hasCapCompletion3`, `isCodeBool_iff`,
  `solveUnaryRow_sound`, `eq_gap_layers`, `prop_runs`, `intervalFact_dyadic_Q0`,
  `isIntervalFact_iff_mixedRadix`, `allIntervalFacts_length_le`,
  `replay_singleton_controls`, `replay_graph_controls`, `thm_complexity`, and
  `thm_cubic_hardness`.
- **Part C (4 declarations):** All 4 `ReviewChecks.lean` declarations
  (`paper_singleton_classification`, `sharp_at_height_one`, `paper_cap2_inP`,
  `paper_cap3_npComplete`).
