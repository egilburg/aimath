import BoundedCodeFactors.WordBasis
import BoundedCodeFactors.Core
import BoundedCodeFactors.WeightedMass
import BoundedCodeFactors.TaggedCode
import BoundedCodeFactors.ForcedBoundary
import BoundedCodeFactors.FourLetterDefs
import BoundedCodeFactors.FourLetterCounterexample
import BoundedCodeFactors.TM2Compiler
import BoundedCodeFactors.PolyTimeFourLetterBase
import BoundedCodeFactors.PolyTimeFourLetterClique
import BoundedCodeFactors.PolyTimeFourLetter

/-!
# Four-Letter Counterexample Edition

Standalone root module for *A four-letter counterexample to bounded nondense factorization*
(Sections 1–4 of the companion report, and Sections 2–3 of the combined report).

Contains strictly the minimal transitive closure needed for the four-letter counterexample:
- `BoundedCodeFactors.WordBasis`: word monoids, codes, and regular language closure.
- `BoundedCodeFactors.Core`: noncommutative formal power series `WordSeries`, `wsStar`,
  `IsThin`, `IsMaximalCode`, `IsBoundedComplex`, `IsBoundedRat`.
- `BoundedCodeFactors.WeightedMass`: positive letter-distribution Kraft–McMillan inequality
  and maximality criterion.
- `BoundedCodeFactors.TaggedCode`: generic tagged code `C = I a ((B* \ JI) a)* J`, unique
  `JI` split, maximality, nonregularity, and finite-horizon truncations.
- `BoundedCodeFactors.ForcedBoundary`: generic forced-boundary identity (`MidSplit`),
  cut bounds, and complex 4D subsum-to-modulus lemma.
- `BoundedCodeFactors.FourLetterDefs`: four-letter alphabet `A4 = {a, b, c, d}`, 0-based
  shortlex bijection on `Bool⁺`, `fourLetterCode`, and `truncFourLetterCode`.
- `BoundedCodeFactors.FourLetterCounterexample`: repeat/change tests, slice equation,
  `theorem_1_fourLetter_math`, `fourLetter_no_rat_factors`, and unnormalized
  `fourLetter_truncation_tradeoff`.
- `BoundedCodeFactors.TM2Compiler`, `PolyTimeFourLetterBase`, `PolyTimeFourLetterClique`,
  `PolyTimeFourLetter`: finite multi-stack Turing machine (`fourLetterFinTM2`) deciding
  literal 4-letter membership in polynomial time (`fourLetterCode_isPolyTimeDecidable`)
  and the complete Theorem 1 bundle (`theorem_1_fourLetter_complete`).
-/
