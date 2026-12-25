# Claim map

Each Comparator statement in [Challenge.lean](../Challenge.lean) and [Solution.lean](../Solution.lean) is listed in [comparator.json](../comparator.json) and proved unconditionally by the ported r5 development in [BinaryTransfer/](../BinaryTransfer/).

The printed sections in r5 and r6 count the disclosure as Section 1.
The original `section_1_*`, `section_3_*` and `section_4_*` Lean names
and their source comments refer to the mathematical sections in order.
They correspond to Sections 2, 4 and 5 of the PDF.

| Report claim | Compared declaration (`BinaryTransferPalomar.*`) | Underlying module and theorem |
|---|---|---|
| Section 2 stability criterion (eq. 1) | `section_1_stability_criterion` | `BinaryTransfer/Stability.lean` (`isFreeSubmonoid_iff_stable`) |
| Theorem 1 (`thm:transfer`, binary transfer) | `theorem_1_binary_transfer` | `BinaryTransfer/Transfer.lean` (`theorem_1_binary_transfer`) |
| Section 4 four-letter factorization (eq. 2) | `section_3_four_letter_factorization` | `BinaryTransfer/Foundation/FourLetter.lean` (`orderedFactorization_fourLetter`, `L4_isRegular`, `L4_not_isFreeSubmonoid`, `L4_infinite_indecomposables`, `L4_not_isFinitelyGenerated`) |
| Section 4 explicit binary instance | `section_3_explicit_binary_instance` | `BinaryTransfer/Foundation/Binary.lean` (`orderedFactorization_binary`, `K1..K5_isRegular`, `K1_isFree`, `K2_isFree`, `K4_isFree`, `K5_isFree`, `K3_not_isFreeSubmonoid`, `K3_infinite_indecomposables`) |
| Section 4 binary instance from Theorem 1 | `section_3_binary_instance_from_transfer` | `BinaryTransfer/Instance.lean` (`binary_instance_summary`) |
| Section 4 unary alphabet minimality | `section_3_unary_alphabet_minimality` | `BinaryTransfer/Foundation/AlphabetLowerBound.lean` (`orderedFactorization_all_free_of_subsingleton`, `orderedFactorization_nontrivial_eq_univ_of_subsingleton`) |
| Theorem 2 (`thm:delay`, five-factor overlap bound) | `theorem_2_five_factor_overlap_equiv` | `BinaryTransfer/FiveFactorOverlap.lean` (`theorem_2_five_factor_overlap_equiv`) |
| Section 5 slot-wise overlap pullback | `section_4_overlap_pullback` | `BinaryTransfer/Instance.lean` (`transfer_overlapCond_pullback`) |
| Section 5 direct overlap counterexample | `section_4_binary_middle_direct_counterexample` | `BinaryTransfer/Instance.lean` (`binary_middle_direct_counterexample`) |

## Key definitions and correspondence notes

- **Submonoids, codes, and freeness:** `IsWordSubmonoid M` requires `[] ∈ M` and closure under list concatenation `++`. `Indecomposable M w` requires `w ∈ M`, `w ≠ []`, and no split `w = u ++ v` with nonempty `u, v ∈ M`. `IsFreeSubmonoid M` requires `IsWordSubmonoid M` and that `{w | Indecomposable M w}` is a uniquely decipherable code (`IsCode`). `IsFinitelyGenerated M` means `M = WordMonoid S` for some `Finset (List A)`. `Language.IsRegular` is Mathlib's DFA regularity predicate.
- **Ordered factorizations:** `OrderedFactorization M` for `M : Fin n → Set (List A)` requires each `M i` to be a word submonoid and every word `w : List A` to have a unique tuple `t : Fin n → List A` with `t i ∈ M i` and `(List.ofFn t).flatten = w`. Empty components are permitted. `orderedFactorization_iff_bijective` in `BinaryTransfer/Foundation/Defs.lean` confirms equivalence with bijectivity of multiplication `∏ i, M i → List A`.
- **Overlap delay `C(p, q)`:** `OverlapCond M p q` quantifies over chains `u : Fin (p + q + 1) → List A` (empty vertices permitted) with all adjacent products `u j.castSucc ++ u j.succ ∈ M` and concludes `u ⟨p, _⟩ ∈ M`. In a 5-factor product (`Fin 5`), slot `2` is the report's middle factor `M₃`.
- **Concrete alphabets in `Challenge.lean`:** To keep `Challenge.lean` strictly within Lean core and Mathlib imports, the binary alphabet `{a, b}` is represented as `Fin 2` (`0 = a`, `1 = b`) and the four-letter alphabet `{x, y, z, t}` as `Fin 4` (`0 = x`, `1 = y`, `2 = z`, `3 = t`). `Solution.lean` transports the proofs from the inductive types `BinaryTransfer.Foundation.AB` and `BinaryTransfer.Foundation.Sigma4` via explicit equivalences `abEquivFin2` and `sigma4EquivFin4`.
- **Four-letter factorization proof method:** The manuscript proves eq. (2) using formal power series `P Σ* Q = L`; the Lean proof in `BinaryTransfer/Foundation/FourLetter.lean` establishes the exact same ordered factorization directly by existence and uniqueness of cuts.
- **Retained auxiliary declarations:** [Audit.lean](../Audit.lean) runs 72 `#check` declarations and 70 transitive `#print axioms` checks, retaining all 62 `#check` and 60 `#print axioms` checks from the original r5 `Audit.lean` and adding `orderedFactorization_nontrivial_eq_univ_of_subsingleton` plus all 9 `BinaryTransferPalomar` Comparator endpoints.
- **Outside formal coverage:** Krob's positional five-factor lower bound (Corollaries III.6, III.8, III.10, III.11), Schützenberger's classical code-factorization framework, Berstel–Perrin–Reutenauer's open-problem framing, and the parallel direct binary construction by Astra 6.2 / Cordero are cited background outside the formalized theorems.

[Original r5 claim map](https://github.com/egilburg/aimath/blob/34afb790e98efaf41811554ebca237b507ed4836/binary_transfer_for_ordered_factorizations/verification/CLAIM_MAP.txt)
