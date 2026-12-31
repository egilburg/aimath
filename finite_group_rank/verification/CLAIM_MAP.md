# Perrin’s rank conjecture for bifix codes

[Report r3](https://github.com/egilburg/aimath/tree/finite_group_rank-r3/finite_group_rank) · [Statements](../Challenge.lean) · [Proofs](../Solution.lean) · [Audit](../Audit.lean) · [Verification](PORT.md)

Section numbers below include the disclosure as §1. The original comments in the Lean files number the mathematical sections from 1. The eight theorems belong to `FiniteGroupRankConjecturePalomar`.

| Report | Formal result | Proof and supporting module |
|---|---|---|
| §§2–3 | The full group on the image of an idempotent in a minimal trim decoder. Every nonempty finite prefix code satisfies k ≤ 1 + C(n−1,d) and the stated lower bounds. Also covers the empty binary code and an example separating the two ranks. | [`uniform_lower_bound`](../Solution.lean#L21) · [LowerBound](../FiniteGroupRankConjecture/LowerBound.lean) |
| §4 | The binary template, its minimal decoder under the stated tail conditions, the move word, the symmetric group for N ≥ 3 and the cyclic examples for d ≥ 1. | [`binary_template_and_rank_two`](../Solution.lean#L66) · [BinaryTemplate](../FiniteGroupRankConjecture/BinaryTemplate.lean) |
| §5 | The ten listed words have a full transitive group of order 32, degree 8 and minimum generator count 3. Ten is minimal at this pair, whereas the conjecture predicts at least 17. | [`ten_word_counterexample`](../Solution.lean#L117) · [TenWord](../FiniteGroupRankConjecture/TenWord.lean) |
| §§5–6 | For N = 2m with m ≥ 2 the idempotent omits 0 and m. The two types of transported edges suffice to bound all returns. | [`even_omission_graph`](../Solution.lean#L141) · [BinaryTemplate](../FiniteGroupRankConjecture/BinaryTemplate.lean) |
| §§6–7 | For k ≥ 3, h = 2k−2, t = 2^m ≥ 4h and q = t^h, a binary code has 2q+2 words and degree 2q. Its transitive group is isomorphic to both displayed groups and has rank k. | [`projective_line_field_family`](../Solution.lean#L206) · [FieldFamily](../FiniteGroupRankConjecture/FieldFamily.lean) |
| §8 | The affine monomial group has minimum generator count k when k ≥ 3, the fields have characteristic two, the subfield has at least four elements and the extension has degree 2k−2. | [`monomial_group_generator_count`](../Solution.lean#L240) · [MonomialRank](../FiniteGroupRankConjecture/MonomialRank.lean) |
| §§6–8 | For every k ≥ 3 and every lower threshold M there is a binary example with d ≥ M and n = d+2. | [`infinite_family_all_ranks`](../Solution.lean#L252) · [BestCoefficients](../FiniteGroupRankConjecture/BestCoefficients.lean) |
| §9 | For k ≥ 2 the optimal additive constant is 1 at rank two and 2 above it. The best real multiplicative coefficient is 1 at every such rank. | [`best_coefficients_corollary`](../Solution.lean#L260) · [BestCoefficients](../FiniteGroupRankConjecture/BestCoefficients.lean) |

## Reading the statements

[Definitions](../FiniteGroupRankConjecture/Defs.lean) use lists with 0 for a and 1 for b. The predicate `HasSyntacticGroupRank` requires the entire unit group of the local monoid acting transitively on the nonempty idempotent image. The lemma [syntaxMorph_eq_iff_syntacticEquiv](../FiniteGroupRankConjecture/LowerBound.lean#L194) identifies equality of transitions with syntactic equivalence. The optional folded-component hypothesis belongs only to the auxiliary comparison with free preimage rank. The branching estimate has no such hypothesis.

The computation [tenWordCode_eq_binaryCode](../FiniteGroupRankConjecture/TenWord.lean#L160) ties the explicit words to the template. [ProjectiveLine](../FiniteGroupRankConjecture/ProjectiveLine.lean) supplies the field and parameter choices used in the family. The two-copy action has degree 2q. The action on pairs represents the same abstract group for counting generators.

The additive predicate uses integer constants. The attained differences also rule out larger real constants. The multiplicative predicate uses real coefficients. The unbounded families leave the minimum at arbitrary prescribed pairs open.
