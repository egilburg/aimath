import FourWordCompletion.Defs
import FourWordCompletion.Words
import FourWordCompletion.Obstruction
import FourWordCompletion.Completion
import FourWordCompletion.Series
import FourWordCompletion.LiConstruction
import FourWordCompletion.Depth
import FourWordCompletion.Unary
import FourWordCompletion.MainTheorem

/-!
# A sharp four-word obstruction to positive code completion

Lean formalization of the report "A sharp four-word obstruction to positive code
completion" (Draft 1, 13 December 2026). See `FourWordCompletion/README.md` for the
claim map, scope notes and the attribution of the reused code of Siyuan Li (MIT License)
in `FourWordCompletion/Li`.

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
