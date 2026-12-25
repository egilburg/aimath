module

public import NeraudSelmiPeriodic.Certificate
public import NeraudSelmiPeriodic.Defs
public import NeraudSelmiPeriodic.Example
public import NeraudSelmiPeriodic.MinHeight
public import NeraudSelmiPeriodic.LinearExcess
public import NeraudSelmiPeriodic.Cutoff
public import NeraudSelmiPeriodic.SmallGapPalette

@[expose] public section

set_option autoImplicit false

/-!
# Counterexample to the Néraud–Selmi Conjecture on Periodic Uncompletable Words

Root module for the Lean 4 formalization of *A counterexample to the Néraud–Selmi conjecture
on periodic uncompletable words*:
- `NeraudSelmiPeriodic.Certificate`: literal kernel-checked certificate in `CodeDegree.Periodic`
  (adapted from `PeriodicLiteralCertificate.lean` in `egilburg/aimath`).
- `NeraudSelmiPeriodic.Defs`: general definitions (`Pref`, `Fact`, `Uncompletable`, `HasMaxHeight`,
  `Height`, `streamLetter`, `streamBlock`, `BoundaryEdge`, `BoundaryWalk`, `HasBoundaryCycle`,
  `ProperPrefixes`, `readerStep`, `readerRun`) and Section 3 lemmas (**Lemma 2**
  `lemma_2_boundary_cycle_iff` and **Lemma 3** `lemma_3_prefix_cycle_iff_pow`).
- `NeraudSelmiPeriodic.Example`: complete **Theorem 1** (`theorem_1_complete`), **Corollary 4**
  (`corollary_4_shortest_excluded_period`), and Appendix A shortest missing factor
  (`shortest_missing_factor_eq_20`).
- `NeraudSelmiPeriodic.MinHeight`: Section 4 canonical pattern reduction
  (`reduction_to_canonical_pattern`), certified 23-pattern refutation checker
  (`checkRefuteTree`, `refutationTrees_verified`), **Theorem 5**
  (`theorem_5_min_height_delay_zero`), and **Corollary 6**
  (`corollary_6_min_height_five_arbitrary_alphabet`).
- `NeraudSelmiPeriodic.LinearExcess`: Section 5 (`\label{sec:lift}`) and Appendix B
  (`\label{app:lift}`) all-height binary lift for `k ≥ 88`, kernel-`decide` verification of all
  2047 short seed gaps (`seedDict_short_gaps_cycle`), 7 acyclic 19-letter seed periods
  (`seedTailPairs_acyclic`), and tails (`computedTail_mem_seedTailPairs`), **Theorem 7**
  (`theorem_7_lift`), and uniform `k + C` refutation (`theorem_7_refutes_uniform_additive_bound`).
- `NeraudSelmiPeriodic.Cutoff`: the explicit height-87 prefix-readable root and exact onset
  for the construction in Appendix B.
- `NeraudSelmiPeriodic.SmallGapPalette`: Section 6 (`\label{sec:palette}`) deciphering delay
  (`HasDecipheringDelay`, `leastDecipheringDelay`), cyclic-shift averaging
  (`cyclic_shift_averaging`), and **Theorem 8** (`theorem_8_small_gap_palette`,
  `theorem_8_small_gap_palette_general`, `theorem_8_small_gap_palette_bidirectional`).
-/
