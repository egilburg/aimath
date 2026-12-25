module

public import CommutativeEquivalenceCounterexample.Defs
public import CommutativeEquivalenceCounterexample.CodeTheory
public import CommutativeEquivalenceCounterexample.Construction
public import CommutativeEquivalenceCounterexample.UniqueDecipherability
public import CommutativeEquivalenceCounterexample.Irreducibility
public import CommutativeEquivalenceCounterexample.Amplification

@[expose] public section

/-!
# A Counterexample to the Commutative Equivalence Conjecture

Root module for the standalone Lean 4 formalization of *A counterexample to the
commutative equivalence conjecture* (public revision r2, 22 December 2026):
- `CommutativeEquivalenceCounterexample.Defs`: binary alphabet `Letter`, words,
  codes, maximality, prefix/suffix sets, synchronization, commutative equivalence,
  noncommutative and commutative polynomials, and the explicit construction of
  `codeC`, `codeC39`, `setT`, and `codeCr`.
- `CommutativeEquivalenceCounterexample.CodeTheory`: binary word counts,
  Kraft–McMillan inequality (`kraft_mcmillan`), maximality from Kraft sum 1
  (`isMaximalCode_of_kraft_eq_one`), and the general prefix counting obstruction
  (`prefix_count_bound`, `not_comm_equiv_prefix_of_places_gt`).
- `CommutativeEquivalenceCounterexample.Construction`: verified binary trie
  evaluation of `ncC = 1 + P(A - 1)Q`, proving `{0, 1}` coefficients,
  `codeC.card = 307`, max length `21`, Kraft sum `1`, `codeC39.card = 39`,
  places required `127 > 126`, `setT.card = 12`, and non-prefix / non-suffix witnesses.
- `CommutativeEquivalenceCounterexample.UniqueDecipherability`: direct Section 4
  word-convolution proof of unique decipherability (`codeC_isCode`) and maximality
  (`codeC_isMaximalCode`), plus direct zero-straddle synchronization proof
  (`codeC_isSynchronized`).
- `CommutativeEquivalenceCounterexample.Irreducibility`: commutation homomorphism,
  Section 5 unique negative quotient coefficient `-1` at `(5, 4)`, Theorem 2
  irreducibility of `polyP` and `polyQ` in `ℤ[a, b]` via `𝔽₇[t]`, Section 6
  letter-probability identities, and Section 7 failure of positive factorization.
- `CommutativeEquivalenceCounterexample.Amplification`: Corollary 3 exact
  amplified family `codeCr r` with `-12^i` at `(5 + 6i, 4 + 9i)` and unboundedness
  of negative coefficient counts and magnitudes.
-/
