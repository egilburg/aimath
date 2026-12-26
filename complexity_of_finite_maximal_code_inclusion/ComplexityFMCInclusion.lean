module

public import ComplexityFMCInclusion.FiberLemma
public import ComplexityFMCInclusion.Order30Core
public import ComplexityFMCInclusion.LocalCertCore
public import ComplexityFMCInclusion.LocalCertFast
public import ComplexityFMCInclusion.LocalCertAll
public import ComplexityFMCInclusion.UnboundedCore
public import ComplexityFMCInclusion.BinaryConstruction
public import ComplexityFMCInclusion.BinaryPositive
public import ComplexityFMCInclusion.BinaryLocking
public import ComplexityFMCInclusion.BinaryColorRecovery
public import ComplexityFMCInclusion.TM2PolyCore
public import ComplexityFMCInclusion.TM2AlgorithmsBase
public import ComplexityFMCInclusion.TM2Algorithms
public import ComplexityFMCInclusion.CookLevinMicro
public import ComplexityFMCInclusion.CookLevinCNF
public import ComplexityFMCInclusion.SourceHardness
public import ComplexityFMCInclusion.UnboundedReduction
public import ComplexityFMCInclusion.BinaryReduction

/-!
# `ComplexityFMCInclusion`

Complete, self-contained, zero-`sorry`, pure-kernel (`decide +kernel`, zero `native_decide`)
Lean 4 formalization of every numbered theorem and lemma in *The Complexity of Finite Maximal
Code Inclusion* (`complexity_of_finite_maximal_code_inclusion`, revision r4), built directly
on `ReutenauerFactorization` and Mathlib's `Turing.FinTM2` polynomial-time computation model:

- **Lemma 1 (`lem:fiber`)** (`FiberLemma`): marker (`lemma_1_fiber_marker_conv`,
  `lemma_1_fiber_marker_poly`) and marker-free (`lemma_1_fiber_nomarker_conv`,
  `lemma_1_fiber_nomarker_poly`) residue-class factorization identities, cyclotomic univariate
  splitting (`univariate_cyclotomic_split`, `square_code_split`), and pins orientation
  (`pins_orientation`).
- **Theorem 1 (`thm:unbounded`)** (`Order30Core`, `LocalCertCore`, `LocalCertFast`,
  `LocalCertAll`, `UnboundedCore`, `TM2PolyCore`, `TM2Algorithms`, `UnboundedReduction`):
  - Variable-alphabet ordinary and positive finite maximal code inclusion are NP-hard
    (`theorem_1_unbounded_ordinary_hard`, `theorem_1_unbounded_positive_hard`), with every
    reduced input a valid code of word length `≤ 30`.
  - For every fixed output-length cap `L ≥ 61`, both variants are NP-complete
    (`theorem_1_fixed_cap_ordinary_np_complete`, `theorem_1_fixed_cap_positive_np_complete`).
  - On satisfiable instances the reduction yields a polynomial-size positive completion of
    word length `≤ 61` (`unbounded_yes_positive_completion`, `unbounded_yes_superalphabet`),
    certified by pure-kernel verification of all 1,571 local profiles (`all_local_profiles_verified`);
    on unsatisfiable instances it excludes all finite maximal completions over every finite
    superalphabet (`unbounded_no_superalphabet`), via the 128-split order-30 clause core
    (`order30_clause_nae`).
  - Bundled in `theorem_1_unbounded`.
- **Lemma 2 (`lem:lock`)** (`BinaryLocking`): for any length-`≤ L` finite maximal completion
  of `D_bin`, every word with fewer than `r` occurrences of `b` has its signed Reutenauer
  factor coefficients locked to the baseline `(P°, Q°)` (`binary_locking`) with exact degrees
  `PF_deg_eq` and `QF_deg_eq`.
- **Theorem 2 (`thm:binary`)** (`BinaryConstruction`, `BinaryPositive`, `BinaryLocking`,
  `BinaryColorRecovery`, `TM2PolyCore`, `TM2Algorithms`, `BinaryReduction`):
  - Over the binary alphabet, ordinary and positive finite maximal code inclusion are
    NP-complete both at maximum output length `≤ max_{w ∈ D} |w|` under
    `2 ^ maxLen D ≤ |D| ^ 15` (`theorem_2_binary_samelen_ordinary_np_complete`,
    `theorem_2_binary_samelen_positive_np_complete`) and with an explicit positive binary
    bound `L` satisfying `2 ^ L ≤ |D| ^ 15` (`theorem_2_binary_cap_ordinary_np_complete`,
    `theorem_2_binary_cap_positive_np_complete`).
  - Bundled in `theorem_2_binary`.
-/
