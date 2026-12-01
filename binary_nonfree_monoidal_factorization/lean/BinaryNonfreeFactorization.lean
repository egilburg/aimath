import BinaryNonfreeFactorization.Defs
import BinaryNonfreeFactorization.FourLetter
import BinaryNonfreeFactorization.Binary
import BinaryNonfreeFactorization.Extensions

/-!
# Binary Ordered Factorization with a Nonfree Factor

Root module for the Lean 4 formalization of *A binary ordered factorization with a nonfree factor*:
- `BinaryNonfreeFactorization.Defs`: word submonoids (`IsWordSubmonoid`, `NontrivialSubmonoid`),
  `WordMonoid`, `IsCode`, `IsPrefixCode`, `IsSuffixCode`, `IsFreeSubmonoid`, `Indecomposable`,
  `IsFinitelyGenerated`, `OrderedFactorization`, and regularity closure wrappers over Mathlib's
  `Language.IsRegular`.
- `BinaryNonfreeFactorization.FourLetter`: Section 3 four-letter alphabet `Sigma4`, boundary-test
  submonoid `L4`, explicit DFAs (`dfaL4Left`, `dfaL4Right`), **Equation (1)**
  (`orderedFactorization_fourLetter`), nonfreeness (`L4_not_isFreeSubmonoid`), and infinite
  generation (`L4_not_isFinitelyGenerated`).
- `BinaryNonfreeFactorization.Binary`: Section 4 binary alphabet `AB`, prefix code `DCode`,
  run-length morphism `pi`, section `repWord`, **Equation (2)** (`orderedFactorization_binary`),
  outer free regular factors (`K1`, `K2`, `K4`, `K5`), middle product DFA (`dfaK3`, `K3_isRegular`),
  and nonfreeness / infinite generation (`K3_not_isFreeSubmonoid`, `K3_not_isFinitelyGenerated`).
- `BinaryNonfreeFactorization.Extensions`: Section 5 alphabet minimality,
  Krob's five-factor lower bound without regularity, and extensions to every finite alphabet
  of size at least two and every factor count at least five. The declaration
  `theorem_1_complete` verifies every clause of **Theorem 1**.
-/
