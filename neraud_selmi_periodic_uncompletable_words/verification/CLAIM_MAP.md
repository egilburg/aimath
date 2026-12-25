# Claim map

Source report: *A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words*, [public r5](https://github.com/egilburg/aimath/blob/93f2bfc4e950cc16ccddf4e331538d1dad30224a/neraud_selmi_periodic_uncompletable_words/neraud_selmi_periodic_uncompletable_words.pdf).

All 14 Comparator endpoints live in [Challenge.lean](../Challenge.lean) (Mathlib-only statement file) and [Solution.lean](../Solution.lean) (namespace `NeraudSelmiPeriodicPalomar`), backed by the ported `NeraudSelmiPeriodic` library. [Audit.lean](../Audit.lean) additionally checks all 134 original `r5` declarations and internal certificates (`CodeDegree.Periodic.*`, `canonicalPatterns_count`, `refutationTrees_verified`, `seedDict_short_gaps_cycle`, `seedTailPairs_acyclic`, `computedTail_mem_seedTailPairs`).

Note on section numbering: in the rendered PDF, Section 1 is *Document status and AI disclosure*, so the numbered mathematical results appear in Sections 2–6 and Appendices A–B.

| Report claim | Comparator endpoint (`NeraudSelmiPeriodicPalomar`) | Backing declaration (`NeraudSelmiPeriodic`) | Notes |
|---|---|---|---|
| **Theorem 1** (Section 2) | `theorem_1_complete` | `theorem_1_complete` (`Example.lean`) | Explicit 25-word binary prefix code `exDict` of height 5, unique length-5 root `00101`, all positive powers for `\|s\| ≤ 5`, missing fifth power for `s = 000001`, exact minimum separator length 6. |
| **Lemma 2** (Section 3) | `lemma_2_boundary_cycle_iff` | `lemma_2_boundary_cycle_iff` (`Defs.lean`) | Boundary cycle on `v^∞` iff `v^m ∈ Fact(X*)` for every `m ≥ 1`, for any finite nonempty dictionary of nonempty words. |
| **Lemma 3** (Section 3) | `lemma_3_prefix_cycle_iff_pow` | `lemma_3_prefix_cycle_iff_pow` (`Defs.lean`) | For a nonempty prefix code of height `≤ h` and `t` of length `h` outside `Pref(X*)`, boundary cycle on `t ++ s` iff `(t ++ s)^h ∈ Fact(X*)`. |
| **Corollary 4** (Section 3) | `corollary_4_shortest_excluded_period` | `corollary_4_shortest_excluded_period` (`Example.lean`) | Every nonempty period of length `< 11` has all positive powers and all stream blocks in `Fact(exDict*)`; `exT ++ exSep6` has length 11 and missing fifth power. |
| **Theorem 5** (Section 4) | `theorem_5_min_height_delay_zero` | `theorem_5_min_height_delay_zero` (`MinHeight.lean`) | For `1 ≤ h ≤ 4`, every prefix code of height `≤ h` and length-`h` root `t ∉ Pref(X*)` admits `s` of length `≤ h` over letters of `t` with `(t ++ s)^h ∉ Fact(X*)`. |
| **Corollary 6** (Section 4) | `corollary_6_min_height_five_arbitrary_alphabet` | `corollary_6_min_height_five_arbitrary_alphabet` (`MinHeight.lean`) | Height 5 is minimal at delay zero over every finite alphabet of cardinality `≥ 2`, realized by lifting `exDict` via a surjection `B → Bool`. |
| **Theorem 7** (Section 5) | `theorem_7_lift` | `theorem_7_lift` (`LinearExcess.lean`) | Explicit binary prefix code `liftCode k` and unique-root saturation `uniqueRootCode k` for every `k ≥ 88`, exact minimum `10M + 1 - j`, matching witness, and `10k ≤ 9 sig + 194 ∧ 9 sig ≤ 10k + 19`. |
| **Corollary to Theorem 7** (Section 5) | `theorem_7_refutes_uniform_additive_bound` | `theorem_7_refutes_uniform_additive_bound` (`LinearExcess.lean`) | For every constant `C`, there is a height-`k` incomplete binary prefix code where every length-`k` root outside `Pref(X*)` survives all separators of length `≤ k + C`. |
| **Witness lower bound** (Sections 5 & 7) | `lift_witness_length_lower_bound` | `lift_witness_length_lower_bound` (`LinearExcess.lean`) | For `k ≥ 88`, any missing `k`-fold witness for `uniqueRootCode k` satisfies `19 k^2 ≤ 9 len + 194 k`. |
| **Theorem 8** (Section 6, general delay) | `theorem_8_small_gap_palette` | `theorem_8_small_gap_palette` (`SmallGapPalette.lean`) | For any finite code of height `≤ k` and delay `d`, each `t ∈ B_X^d` admits gaps of length `≤ 2k - 1` with at most `2 * (Nat.log 2 (k + 1) + 1)` distinct gaps, and at most `2` if the reversed code also has finite delay. |
| **Theorem 8** (Section 6, least delay) | `theorem_8_small_gap_palette_least_delay` | `theorem_8_small_gap_palette_least_delay` (`SmallGapPalette.lean`) | Instantiation of Theorem 8 at `d = leastDecipheringDelay X`. |
| **Appendix A** | `shortest_missing_factor_eq_20` | `shortest_missing_factor_eq_20` (`Example.lean`) | Explicit missing factor `w20` of length 20 and proof that every binary word of length `< 20` is a factor of `exDict*`. |
| **Appendix B** (height 87) | `liftRoot_87_prefix_readable` | `liftRoot_87_prefix_readable` (`Cutoff.lean`) | Completing `liftRoot 87` with `0^25` yields two codewords of `liftCode 87`. |
| **Appendix B** (cutoff 88) | `liftConstruction_cutoff` | `liftConstruction_cutoff` (`Cutoff.lean`) | `88` is the least onset `h` such that `liftRoot k ∉ Pref(liftCode k *)` for all `k ≥ h`. |

Internal certificates checked in `Audit.lean`:
- Height-five literal certificate (`Certificate.lean`): `CodeDegree.Periodic.all_powers_factor`, `t_root_uncompletable`, `dictionary_prefix_free`, `height_five`, `excluded_power_missing`.
- Appendix A root-pattern refutation (`MinHeight.lean`): `canonicalPatterns_count` (23 canonical patterns), `refutationTrees_verified`, `checkRefuteTree_sound`, `reduction_to_canonical_pattern`.
- Appendix B seed checks (`LinearExcess.lean`): `seedDict_short_gaps_cycle` (2,047 short seed gaps), `seedTailPairs_acyclic` (7 acyclic 19-letter seed periods), `computedTail_mem_seedTailPairs`.

Unformalized scope:
- The open uniform linear one-gap upper bound.
- External literature comparisons in Section 7.
