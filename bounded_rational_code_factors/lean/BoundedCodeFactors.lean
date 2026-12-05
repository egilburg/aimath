import FourLetterEdition
import BoundedCodeFactors.WordMorphism
import BoundedCodeFactors.BinaryExtension
import BoundedCodeFactors.PolyTimeBinaryDecode
import BoundedCodeFactors.PolyTimeBinary
import BoundedCodeFactors.RationalSeries
import BoundedCodeFactors.ThinMass
import BoundedCodeFactors.Mass
import BoundedCodeFactors.RegularCase
import BoundedCodeFactors.Converse
import BoundedCodeFactors.ClassicalExamples
import BoundedCodeFactors.RotationCounterexample

/-!
# Bounded Nondense Factorization of Maximal Codes

Root module for the full Lean 4 formalization of *Bounded nondense factorization of maximal codes*
(combined review draft, Sections 1–7 and Appendix A):

1. **Four-letter counterexample (`FourLetterEdition`, Sections 2–3):**
   - `WordBasis`, `Core`, `WeightedMass`, `TaggedCode`, `ForcedBoundary`, `FourLetterDefs`,
     `FourLetterCounterexample`: `theorem_1_fourLetter_math`, `fourLetter_no_rat_factors`,
     `fourLetter_truncation_tradeoff`.
   - `TM2Compiler`, `PolyTimeFourLetterBase`, `PolyTimeFourLetterClique`, `PolyTimeFourLetter`:
     `fourLetterCode_isPolyTimeDecidable`, `theorem_1_fourLetter_complete`.
2. **Binary extension (Section 4):**
   - `WordMorphism`, `BinaryExtension`: 4-word binary prefix code `hDict4`, pullback maximality,
     reset-bit alignment, interior `q₁` cuts, `theorem_1_binary_math`, `binary_no_rat_factors`,
     and unnormalized `binary_truncation_tradeoff`.
   - `PolyTimeBinaryDecode`, `PolyTimeBinary`: linear-time 3-state binary decoder composed via
     `Spec.lift` with `checkSource4Prog`, giving `binaryCode_isPolyTimeDecidable`,
     `theorem_1_binary_complete`, and `theorem_1_combined_complete`.
3. **Regular maximal codes & converse (Sections 5–6):**
   - `RationalSeries`, `ThinMass`, `Mass`: integral rational series, factor completeness,
     and **Lemma 3** (`hasFiniteMass_of_isThin`, `isThin_of_isRegular_hasFiniteMass`).
   - `RegularCase`: `PartialDFA`, suffix construction, and **Theorem 2**
     (`theorem_2_regular_maximal_code_factorization`, `theorem_2_exists`).
   - `Converse`: **Proposition 4** (`proposition_4_converse`).
4. **Classical factors & unbounded example (Section 1 remarks & Section 7):**
   - `ClassicalExamples`: unary maximal codes (`unary_maximal_code_eq_singleton`,
     `unary_singleton_factorization`), prefix/suffix factorizations and bifix tower identity
     (`bifix_tower_identity`), and the unbounded dense `K = A³` example
     (`A3_context_factorization`, `P3_not_isBoundedInt`, `P3_not_isBoundedComplex`,
     `P3_not_isThin`).
5. **Second binary counterexample on powers of zero (Appendix A):**
   - `RotationCounterexample`: unary rotation tests reusing `TaggedCode` with `Σ = Unit` and
     3-word prefix encoding `hDict3`, Fibonacci arc cover, discrete-grid `ℓ²` dyadic band bound,
     `rotation_counterexample_math`, and `rotation_truncation_log_tradeoff` (`Ω(log N)`).
-/
