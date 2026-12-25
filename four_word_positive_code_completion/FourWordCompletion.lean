module

public import FourWordCompletion.Defs
public import FourWordCompletion.Words
public import FourWordCompletion.Obstruction
public import FourWordCompletion.Completion
public import FourWordCompletion.Series
public import FourWordCompletion.LiConstruction
public import FourWordCompletion.Depth
public import FourWordCompletion.Unary
public import FourWordCompletion.MainTheorem

/-!
# A sharp four-word obstruction to positive code completion

Lean formalization of the report "A sharp four-word obstruction to positive code
completion" (edition r2, 13 December 2026). See `README.md` and `verification/CLAIM_MAP.md`
for the claim map, scope notes, and the attribution of the reused code of Siyuan Li
(MIT License) in `FourWordCompletion/Li`.

Main declarations:
* `FourWordCompletion.main_theorem` — Theorem 1 (i) and (ii);
* `FourWordCompletion.least_size_four` — Theorem 1 (iii), conditional on the cited
  three-word completion theorem (`SmallCodeCompletion`);
* `FourWordCompletion.local_obstruction` — the obstruction already at length six;
* `FourWordCompletion.consistent_through_five` — sharpness of the depth;
* `FourWordCompletion.Series.isPositive_iff_factorization` — the factorization form;
* `FourWordCompletion.LiPoly.one_sub_liCode_eq_factorization` — `1 - C = Q₀ (1 - A) S₀`;
* `FourWordCompletion.LiPoly.no_nonneg_factorization` — minimality of one negative sign;
* `FourWordCompletion.unary_hasPositiveCompletion` — two letters are necessary.
-/

