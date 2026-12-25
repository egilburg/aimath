module

public import BinaryTransfer.Stability
public import BinaryTransfer.Transfer
public import BinaryTransfer.FiveFactorOverlap
public import BinaryTransfer.Instance
public import BinaryTransfer.Foundation.AlphabetLowerBound

@[expose] public section

/-!
# Binary Transfer for Ordered Factorizations and Five-Factor Overlap Bound

Root module for the Lean 4 formalization of *A binary transfer for ordered factorizations and a
five-factor overlap bound* (revision r3):
- `BinaryTransfer.Stability`: Schützenberger's stability criterion `isFreeSubmonoid_iff_stable`
  (eq. 1), Krob's overlap delay `OverlapCond`, `overlapCond_implies_isFreeSubmonoid`,
  `overlapCond_pullback`, and `isRegular_preimage_hom`.
- `BinaryTransfer.Transfer`: **Theorem 1** (`theorem_1_binary_transfer`), transferring any
  ordered factorization over a finite alphabet whose last factor's nonempty words share an initial
  letter to a binary ordered factorization preserving freeness and regularity in every factor.
- `BinaryTransfer.FiveFactorOverlap`: **Theorem 2** (`theorem_2_five_factor_overlap_equiv`),
  showing over any alphabet that the middle factor of a 5-factor ordered factorization is free iff
  it satisfies `C(4, 4)` iff it satisfies `C(p, q)` for some finite pair.
- `BinaryTransfer.Instance`: instantiating Theorem 1 on `Sigma4.factor4` to obtain a regular binary
  5-factor ordered factorization with nonfree middle failing every `C(p, q)`.
-/
