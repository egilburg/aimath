module

public import PeriodicShiftCodes.Defs
public import PeriodicShiftCodes.Overlap
public import PeriodicShiftCodes.Lyndon
public import PeriodicShiftCodes.Completion
public import PeriodicShiftCodes.LengthBound
public import PeriodicShiftCodes.Examples

@[expose] public section

/-!
# Completing Codes in Periodic Shifts

Root module for the formalization of *Completing codes in periodic shifts*:
- `PeriodicShiftCodes.Defs`: alphabets, nonempty words, `wordPower`, `WordMonoid`, `IsCode`,
  factors, periodic sequences `ℤ → A`, `PeriodicOrbit`, `ShiftFact`, `CompleteIn`,
  `Unbordered`, `Primitive`, and `IsLyndon`.
- `PeriodicShiftCodes.Overlap`: primitivity and distinct rotations of unbordered words,
  overlap rigidity of unbordered powers, and **Lemma 3** (`isCode_insert_wordPower_of_unbordered`).
- `PeriodicShiftCodes.Lyndon`: least periods, primitivity of minimal period words,
  Lyndon rotations are unbordered, and `Fintype` lift (`exists_unbordered_least_period_word`).
- `PeriodicShiftCodes.Completion`: **Theorem 1** (`theorem_1_periodic_completion`,
  `theorem_1_periodic_completion_explicit`, `theorem_1_periodic_completion_finite`)
  and **Corollary 4** (`corollary_4_finite_union_completion`,
  `corollary_4_finite_union_completion_ncard`).
- `PeriodicShiftCodes.LengthBound`: Section 5 phase-graph acyclicity and explicit length
  bound `|u^m| ≤ (h + 1) p + h - 2` (`theorem_length_bound_completion`).
- `PeriodicShiftCodes.Examples`: **Example 2** (`{aba}` in `(ab)^ℤ`) and the Section 3
  bordered counterexample (`{b, bab}` and `ababa` in `(ababa)^ℤ`).
-/
