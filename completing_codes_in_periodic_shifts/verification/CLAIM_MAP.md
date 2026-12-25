# Claim map

Each Comparator statement in [Challenge.lean](../Challenge.lean) and [Solution.lean](../Solution.lean) is listed in [comparator.json](../comparator.json) and proved unconditionally by the ported r3 development in [PeriodicShiftCodes/](../PeriodicShiftCodes/).

| Report claim | Compared declaration (`PeriodicShiftCodesPalomar.*`) | Underlying module and theorem |
|---|---|---|
| Theorem 1 (`thm:periodic`) | `theorem_1_periodic_completion` | `PeriodicShiftCodes/Completion.lean` (`theorem_1_periodic_completion`) |
| Theorem 1 (explicit unbordered least-period power witness) | `theorem_1_periodic_completion_explicit` | `PeriodicShiftCodes/Completion.lean` (`theorem_1_periodic_completion_explicit`) |
| Theorem 1 (finiteness preservation) | `theorem_1_periodic_completion_finite` | `PeriodicShiftCodes/Completion.lean` (`theorem_1_periodic_completion_finite`) |
| Example 2 (alternating orbit `(ab)^ℤ` and `{aba}`) | `example_2_alternating_orbit` | `PeriodicShiftCodes/Examples.lean` (`altSeq_hasSeqPeriod`, `ex2Code_subset`, `example2_*`) |
| Section 3 overlap rigidity | `section_3_overlap_rigidity` | `PeriodicShiftCodes/Overlap.lean` (`wordPower_overlap_mod`) |
| Lemma 3 (`lem:power`) | `lemma_3_insert_unbordered_power` | `PeriodicShiftCodes/Overlap.lean` (`isCode_insert_wordPower_of_unbordered`) |
| Section 3 bordered counterexample (`{b, bab}` and `ababa`) | `section_3_bordered_counterexample` | `PeriodicShiftCodes/Examples.lean` (`p5Seq_hasSeqPeriod`, `ex3Code_subset`, `counterexample_*`) |
| Section 5 factor length bound (`p ≥ 2` and `h(p + 1) - 2`) | `section_5_factor_length_bound` | `PeriodicShiftCodes/LengthBound.lean` (`leastPeriod_ge_two_of_incomplete`, `factor_wordMonoid_length_le`) |
| Section 5 added-word length bound (`\|u^m\| ≤ (h + 1)p + h - 2`) | `section_5_length_bound_completion` | `PeriodicShiftCodes/LengthBound.lean` (`theorem_length_bound_completion`) |
| Corollary 4 (`cor:union`, union of `r` periodic orbits) | `corollary_4_finite_union_completion` | `PeriodicShiftCodes/Completion.lean` (`corollary_4_finite_union_completion_ncard`) |

## Key definitions and correspondence notes

- **Codes and monoids:** `IsCode X` requires both nonemptiness of every word in `X` and uniqueness of list factorizations into words of `X`, matching the report's convention `X ⊆ A⁺`. `WordMonoid X` is `X*` (including the empty concatenation `[]`). `IsFactor v w` is contiguous infix containment `v <:+: w`, and `Fact L` is the factor language of `L`.
- **Periodic orbits and completeness:** `PeriodicOrbit f` is the integer shift orbit `{g | ∃ k : ℤ, g = shift f k}` of a periodic bi-infinite sequence `f : ℤ → A`. `ShiftFact S` is `Fact(S)`, `CompleteIn S X` is `ShiftFact S ⊆ Fact (WordMonoid X)`, and `IsLeastPeriod f p` selects the least positive period `p`.
- **Natural-number subtraction in Section 5:** For a finite nonempty incomplete code `X` with `h = maxWordLength X` and least period `p`, codeword nonemptiness gives `h ≥ 1` and `leastPeriod_ge_two_of_incomplete` gives `p ≥ 2`, so `h * (p + 1) - 2 ≥ 1` and `(h + 1) * p + h - 2 ≥ 3` never truncate in `ℕ`.
- **Concrete binary examples:** In `Challenge.lean` and `Solution.lean`, `example_2_alternating_orbit` and `section_3_bordered_counterexample` use `Fin 2` (`0 = a`, `1 = b`) so `Challenge.lean` needs only Lean core and Mathlib imports; `Solution.lean` transports the proofs from `PeriodicShiftCodes.AB` in `Examples.lean`.
- **Retained auxiliary theorems:** [Audit.lean](../Audit.lean) also audits all 35 original r3 declarations, including `Unbordered.primitive`, `Unbordered.rotate_inj`, `Primitive.rotate_inj`, `IsLyndon.unbordered` (Lothaire Proposition 5.1.2), `exists_unbordered_least_period_word`, `phaseGraph_acyclic`, and `corollary_4_finite_union_completion` (Finset witness form).
- **Outside formal coverage:** The classification of irreducible zero-entropy sofic shifts as single periodic orbits, synthesis with Béal–Perrin's positive-entropy construction, regularity preservation, and auxiliary period/phase observations after the bordered counterexample remain written exposition in the report.

[Original r3 claim map](https://github.com/egilburg/aimath/blob/564ffc01f230a1d7b1abb1d1d96a8881b184f707/completing_codes_in_periodic_shifts/verification/CLAIM_MAP.txt)
