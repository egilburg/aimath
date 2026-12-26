module

public import SharpCubicCodeCompletion.CoreDefs
public import SharpCubicCodeCompletion.IntervalFactorization
public import SharpCubicCodeCompletion.CubicStructure
public import SharpCubicCodeCompletion.UnarySolver
public import SharpCubicCodeCompletion.BalancedCharts
public import SharpCubicCodeCompletion.RunsCutoff
public import SharpCubicCodeCompletion.TransportOrder
public import SharpCubicCodeCompletion.Cap3Decidability
public import SharpCubicCodeCompletion.Singletons
public import SharpCubicCodeCompletion.Cap2PolyTime
public import SharpCubicCodeCompletion.Cap3Hardness
public import SharpCubicCodeCompletion.VarAlphaCap3NP

/-!
# Sharp Order Bounds and a Complexity Transition for Finite Maximal Code Completion

Root module for the Lean 4 formalization of *Sharp order bounds and a complexity transition
for finite maximal code completion* (`sharp_cubic_code_completion`, revision r2):

- `SharpCubicCodeCompletion.CoreDefs`: non-`a` counts, `a`-run decompositions, height bounds,
  cap-`k` completion predicates, Reutenauer converse certification, unary alphabet base case,
  and kernel-decidable sparse-polynomial witness verifiers.
- `SharpCubicCodeCompletion.IntervalFactorization`: Krasner–Ranulac mixed-radix structure of
  ordinary interval factorizations (`#Fact(n) ≤ n^3`), dyadic `Q₀` characterization, lifted
  complements, residue congruence, and `extendComplement`.
- `SharpCubicCodeCompletion.CubicStructure`: De Felice cubic positivity over `{a, b}` and
  arbitrary finite alphabets (`lem_structure`, `eq_gap_layers`).
- `SharpCubicCodeCompletion.UnarySolver`: unary row characterization (`lem_unary_row`) and
  exact cap-2 solver (`natSolveCap2`, `solveCap2_sound`, `solveCap2_complete_of_order_le`).
- `SharpCubicCodeCompletion.BalancedCharts`: balanced chart equations (`lem_chart`, `eq_oneout`,
  `BalancedChart.toCubicCompletion`) and worked example `{aabb, aabbb, bb}`.
- `SharpCubicCodeCompletion.RunsCutoff`: `a`-run cutoff compression (`prop_runs_unary`,
  `prop_runs`, `prop_runs_card_bound`).
- `SharpCubicCodeCompletion.TransportOrder`: sharp pure-letter order bound `n ≤ 2H`
  (`thm_order`, `thm_order_cap2`), cap-2 completeness (`solveCap2_iff_hasCapCompletion`), and
  cap-2 multiword sharpness (`sharp_cap2_multiword_order_2H`).
- `SharpCubicCodeCompletion.Cap3Decidability`: computable Sardinas–Patterson `IsCode` checker
  (`isCodeBool`), computable cap-3 solver and witness reconstructor over arbitrary finite alphabets
  (`solveCap3Alpha`, `solveCap3`, `decidable_hasCapCompletion3`, `thm_order_decidable_reconstruct`,
  `thm_order_decidable_reconstruct_alpha`).
- `SharpCubicCodeCompletion.Singletons`: complete singleton classification (`thm_single`,
  `thm_single_nonexceptional`, `thm_single_exceptional_eq_impossible`,
  `thm_single_exceptional_eq_cap4`, `thm_single_exceptional_ne_bounds`, `thm_single_sharp_2H`
  for all `H ≥ 1`, and `replay_singleton_controls`).
- `SharpCubicCodeCompletion.Cap2PolyTime`: variable-alphabet cap-2 decision in `P` and explicit
  polynomial-time witness reconstruction (`cap2_inP`, `cap2_reconstruct_polyTime`,
  `cap2_reconstruct_sound`).
- `SharpCubicCodeCompletion.Cap3Hardness`: binary cap-3 `NP`-completeness both without promises
  (`BinaryCap3FMCInclusion`, `binaryCap3_inNP`, `binaryCap3_npComplete`) and under the UD and
  `{2, 3}`-marker promise (`BinaryCap3UDMarkers23FMCInclusion`, `graphToCap3Dict_isCode`,
  `graphToCap3Dict_markers`, `graph3Colorable_to_binaryCap3UDMarkers23`,
  `binaryCap3UDMarkers23_npComplete`, and `replay_graph_controls`).
- `SharpCubicCodeCompletion.VarAlphaCap3NP`: uniform growing-alphabet cap-3 `NP`-completeness
  (`VarAlphaCap3FMCInclusion`, `card_cap3_words_le_fin`, `varAlphaCap3_inNP`,
  `binaryCap3_to_varAlphaCap3`, `binaryCap3UDMarkers23_to_varAlphaCap3`,
  `graph3Colorable_to_varAlphaCap3`, `varAlphaCap3_npHard`, `varAlphaCap3_npComplete`).
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

/-- **Theorem (`thm:single`)**: Consolidated singleton classification for nonempty words `w` with
at most three non-`a` letters over any finite alphabet, together with the sharp `2H` family for
all `H ≥ 1`. -/
theorem thm_single {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {w : List A} (hne : w ≠ []) (hcap : nonACount a w ≤ 3) :
    (isExceptionalSingleton a w = none →
      ∃ n, 1 ≤ n ∧ n ≤ heightBound a {w} + 1 ∧ HasCapCompletionOrder a 3 n {w}) ∧
    (∀ i, 1 ≤ i → isExceptionalSingleton a w = some (i, i) →
      ¬ HasCapCompletion a 3 {w} ∧ HasCapCompletion a 4 {w}) ∧
    (∀ i j, i ≠ j → isExceptionalSingleton a w = some (i, j) →
      (∃ n, 1 ≤ n ∧ n ≤ 2 * max i j ∧ HasCapCompletionOrder a 3 n {w}) ∧
      (∀ n, HasCapCompletionOrder a 3 n {w} → i + j + 1 ≤ n)) ∧
    (∀ (β δ : A), β ≠ a → δ ≠ a → ∀ H, 1 ≤ H →
      let u := List.replicate H a ++ [β] ++ List.replicate (H - 1) a ++ [δ] ++
               List.replicate H a ++ [β] ++ List.replicate (H - 1) a
      HasCapCompletionOrder a 3 (2 * H) {u} ∧
      (∀ n < 2 * H, ¬ HasCapCompletionOrder a 3 n {u})) :=
  ⟨fun hnon => thm_single_nonexceptional a hne hcap hnon,
   fun _ hi hex => ⟨thm_single_exceptional_eq_impossible a hi hex,
     thm_single_exceptional_eq_cap4 a hi hex⟩,
   fun _ _ hne_ij hex => thm_single_exceptional_ne_bounds a hne_ij hex,
   fun β δ hβ hδ H hH => thm_single_sharp_2H a β δ hβ hδ H hH⟩

/-- **Theorem (`thm:complexity`)**: Complexity transition between cap 2 and cap 3 for explicitly
spelled inputs and alphabet: variable-alphabet cap-2 completion is in `P` with a polynomial-time
TM2 witness reconstructor, variable-alphabet cap-3 completion is `NP`-complete, and binary cap-3
hardness holds both unconditionally and under the UD `{2, 3}`-marker promise. -/
theorem thm_complexity :
    ComplexityFMCInclusion.InP VarAlphaCap2FMCInclusion ∧
    ComplexityFMCInclusion.IsPolyTimeFn tm2Cap2Reconstruct ∧
    ComplexityFMCInclusion.NPComplete VarAlphaCap3FMCInclusion ∧
    ComplexityFMCInclusion.NPComplete BinaryCap3FMCInclusion ∧
    ComplexityFMCInclusion.NPComplete BinaryCap3UDMarkers23FMCInclusion :=
  ⟨cap2_inP, cap2_reconstruct_polyTime, varAlphaCap3_npComplete,
   binaryCap3_npComplete, binaryCap3UDMarkers23_npComplete⟩

/-- **Unnumbered Hardness Theorem (`thm:cubic-hardness`)**: Binary cap-3 finite maximal code
inclusion is `NP`-complete via a polynomial-time many-one reduction from `Graph3ColorableLanguage`,
both unconditionally and under the UD promise with all supplied words having marker degree
in `{2, 3}`. -/
theorem thm_cubic_hardness :
    ComplexityFMCInclusion.InNP BinaryCap3FMCInclusion ∧
    ComplexityFMCInclusion.InNP BinaryCap3UDMarkers23FMCInclusion ∧
    ComplexityFMCInclusion.PolyManyOneReducible
      ComplexityFMCInclusion.Graph3ColorableLanguage BinaryCap3FMCInclusion ∧
    ComplexityFMCInclusion.PolyManyOneReducible
      ComplexityFMCInclusion.Graph3ColorableLanguage BinaryCap3UDMarkers23FMCInclusion ∧
    ComplexityFMCInclusion.NPHard BinaryCap3UDMarkers23FMCInclusion ∧
    ComplexityFMCInclusion.NPComplete BinaryCap3UDMarkers23FMCInclusion :=
  ⟨binaryCap3_inNP, binaryCap3UDMarkers23_inNP,
   graph3Colorable_to_binaryCap3, graph3Colorable_to_binaryCap3UDMarkers23,
   binaryCap3UDMarkers23_npHard, binaryCap3UDMarkers23_npComplete⟩

end SharpCubicCodeCompletion
