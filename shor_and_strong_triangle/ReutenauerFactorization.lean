module

public import ReutenauerFactorization.FPS
public import ReutenauerFactorization.MinimalIdeal
public import ReutenauerFactorization.PolyDivision
public import ReutenauerFactorization.GaussLemma
public import ReutenauerFactorization.FlowerAutomaton
public import ReutenauerFactorization.MainTheorem
public import ReutenauerFactorization.Corollaries

/-!
# Reutenauer's Factorization Theorem for Finite Maximal Codes

Root module for the Lean 4 formalization of Reutenauer's factorization theorem
(`C - 1 = P * (A - 1) * Q` with `P, Q ∈ ℤ⟨A⟩` and `P [] = Q [] = 1` for every finite
maximal code `C` over a finite alphabet `A`):

- `ReutenauerFactorization.FPS`: bundled noncommutative formal power series `FPS A R`,
  `Semiring`/`Ring`/`Algebra` instances, polynomial predicate `IsPoly`, degree `deg`,
  leading homogeneous part `lead`, left shift `leftShift`, and `restrictRingHom`.
- `ReutenauerFactorization.MinimalIdeal`: column-minimal-rank matrices and the existence of a
  positive row/column scaling for bounded nonnegative matrix representations
  (`exists_row_col_const_sum`).
- `ReutenauerFactorization.PolyDivision`: noncommutative right/left division by monic-leading
  polynomials (`left_div_mod`, `right_div_mod`), including division by `1 - A`.
- `ReutenauerFactorization.GaussLemma`: noncommutative content, primitivity, Gauss's lemma
  (`isPrimitive_mul`), and integer lifting (`FPS.lift_factorization_int_of_rat`).
- `ReutenauerFactorization.FlowerAutomaton`: flower automaton representation of `C*` and
  polynomial-modulo-`C*` series decomposition (`flowerMat_series_decomp`), together with
  rational-to-polynomial factorization over `ℚ` (`FPS.factor_one_sub_char_over_field`).
- `ReutenauerFactorization.MainTheorem`: the main factorization theorem in both bundled
  (`reutenauer_factorization_fps`) and unbundled (`reutenauer_factorization`) forms.
- `ReutenauerFactorization.Corollaries`: formal series inversion (`reutenauer_star_identity`),
  converse characterization (`reutenauer_converse_nonneg`, `reutenauer_converse_char`),
  subalphabet restriction (`reutenauer_subalphabet_inj`, `reutenauer_subalphabet_set`),
  and pure power existence/uniqueness (`exists_unique_pure_power`).
-/
