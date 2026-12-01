import BoundedCodeFactors.Series
import BoundedCodeFactors.Mass
import BoundedCodeFactors.RegularCase
import BoundedCodeFactors.Counterexample
import BoundedCodeFactors.Converse
import BoundedCodeFactors.PolyTime

/-!
# Bounded Nondense Factorizations of Maximal Codes

Root module for the Lean 4 formalization of *Bounded nondense factorizations of maximal codes*
(revision r2):
- `BoundedCodeFactors.Series`: noncommutative formal power series `WordSeries`, Cauchy product,
  formal Kleene star `wsStar`, `IsThin` (nondense), `IsMaximalCode`, `IsBoundedInt` /
  `IsBoundedComplex`, and integral rational series `IsRationalSeries` with closure lemmas.
- `BoundedCodeFactors.Mass`: uniform Bernoulli mass `wordMass` / `langMass` in `ℝ≥0∞`,
  maximal-code factor completeness (`IsMaximalCode.factor_complete`), Kraft–McMillan inequality
  (`kraft_mcmillan`, `langMass_eq_one_of_isCode_wordMonoid_top`), and **Lemma 3**
  (`hasFiniteMass_of_isThin`, `isThin_of_isRegular_hasFiniteMass`).
- `BoundedCodeFactors.RegularCase`: partial and total deterministic automata (`PartialDFA`),
  suffix construction `suffStar` / `suffBoundary`, and **Theorem 2**
  (`theorem_2_regular_maximal_code_factorization`, `theorem_2_exists`).
- `BoundedCodeFactors.Counterexample`: Sections 4–5 tagged endpoint binary code
  `endpointBinaryCode`, forced-boundary identity, slice equation, **Theorem 1**
  (`theorem_1_endpoint_counterexample`), and finite-horizon truncation tradeoff
  (`truncation_tradeoff`).
- `BoundedCodeFactors.Converse`: Section 3.2 **Proposition 4** (`proposition_4_converse`),
  characterizing regular maximal codes among nonnegative integral series with zero constant
  coefficient.
- `BoundedCodeFactors.PolyTime`: formal polynomial-time decidability (`IsPolyTimeDecidable` via
  Mathlib's `TM2ComputableInPolyTime` with finite stack alphabets everywhere) for
  `endpointBinaryCode` (`endpointBinaryCode_isPolyTimeDecidable`) and the complete **Theorem 1**
  bundle (`theorem_1_complete`).

*Out of scope*: Appendix A's secondary unary-rotation counterexample is outside this library's
scope.
-/
