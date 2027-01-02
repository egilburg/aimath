# Full cycles in the groups of finite maximal codes (Lean v4.37.1)

Standalone Lean `v4.37.1` / Mathlib formalization (Palomar format, module system)
covering **Sections 2–14** of *Full cycles in the groups of finite maximal codes*
(`full_cycles_in_prefix_codes`, public edition `r2`, CC BY 4.0) unconditionally,
with zero `sorry` outside `Challenge.lean`, zero external hypotheses, and axioms
strictly contained in `{propext, Classical.choice, Quot.sound}`.

## Headline Results Formalized (14 Comparator Targets)

All 14 targets in `Challenge.lean` / `Solution.lean` are proved unconditionally
from Mathlib primitives (binary alphabets encoded as `Fin 2`, where `0 = a` and
`1 = b`; no `String` or `Char` primitives):

1. **`bifix_letter_order_eq_degree`** (§3.3): Every finite maximal bifix code
   with a letter of order `m` has degree `d = m`.
2. **`prefix_letter_order_eq_degree_hasFullCycle`** (§3.3): A finite maximal
   prefix code with a letter of order `m = d` has a full `d`-cycle.
3. **`arbitrary_code_letter_order_ge_two_mul_degree`** (§8.1): Every letter of
   any arbitrary finite maximal code of degree `d` without a full `d`-cycle has
   order `m ≥ 2d` (proved via Equation (3) double cyclic factorizations of
   `ℤ/mℤ` on the flower automaton, which also yields `d ∣ m` internally).
4. **`base_k3_code_groups`** (§§4–7, §13): At `k = 3` (`d = 6`), explicit binary
   maximal prefix codes with letter orders `24, 12` realize the solvable
   36-element even stabilizer of two triples (no `6`-cycle), the indecomposable
   primitive simple group `Alt_6` of order `360` (no `6`-cycle), and the
   indecomposable group `Sym_6` of order `720` (with a `6`-cycle).
5. **`base_family_groups`** (§§4–7, §13): For every odd `k ≥ 3` (`d = 2k`), the
   same family with letter orders `8k, 4k` realizes the even block stabilizer of
   order `(k!)^2` (no `2k`-cycle), indecomposable `Alt_{2k}` (primitive, simple,
   order `(2k)!/2`, `(2k - 2)`-transitive, no `2k`-cycle), and indecomposable
   `Sym_{2k}` (order `(2k)!`, with a `2k`-cycle).
6. **`general_no_full_cycle_bounds`** (§7): Any subgroup of `Sym(Ω)` (`|Ω| ≥ 2`)
   without a full cycle has order at most `|Ω|!/2` and is not
   `(|Ω| - 1)`-transitive.
7. **`degree_four_hasFullCycle`** (§8): Every finite maximal code (arbitrary,
   not just prefix) of degree `4` over a nonempty alphabet has a full `4`-cycle.
8. **`least_degree_six`** (§§4–8): Every finite maximal code (arbitrary) of
   degree `d < 6` has a full cycle, establishing `6` as the least degree of
   failure with or without primitivity.
9. **`condition_four_criteria`** (§9): Condition (4) holds for all finite
   maximal prefix codes and for any finite maximal code with a letter order `m`
   such that `m / d` is prime.
10. **`primitive_solvable_normal_code_hasFullCycle`** (§§8, 10): Under Condition
    (4) (hence unconditionally for all finite maximal prefix codes), any finite
    maximal code with a primitive group containing a nontrivial solvable normal
    subgroup has a full cycle (for all degrees, including `d = 4`).
11. **`degree_six_classification_cond4`** (§11): Under Condition (4), every
    transitive subgroup of `Sym_6` without a `6`-cycle is permutationally
    isomorphic to either the 36-element even stabilizer of two triples or `Alt_6`.
12. **`degree_six_prefix_code_classification`** (§11): Unconditional consequence
    for every finite maximal prefix code of degree `6` without a `6`-cycle.
13. **`even_non_pow_two_alternating_indecomposable`** (§§12–13): For every even
    `d ≥ 6` not a power of two, there exists an indecomposable finite maximal
    binary prefix code of degree `d` whose Suschkewitch group is `Alt_d`
    (primitive, simple, order `d!/2`, `(d - 2)`-transitive, no `d`-cycle).
14. **`alt10_simultaneous_equality`** (§14): Explicit 74-state binary maximal
    prefix code (`alternating10.csv`, verified state-for-state in
    `Alternating10.lean`) of degree `10`, 22 minimal images, group `Alt_{10}`
    (no `10`-cycle), and both letter orders equal to `20 = 2d`.

Note: `condition_four_criteria` part (a) and
`degree_six_prefix_code_classification` are stated on complete DFAs via
`firstReturns M` (equivalent to arbitrary finite maximal prefix codes via their
literal automaton `prefixDFA`). Descriptive table metadata (base `k = 3` minimal
state counts `73, 70, 73` and word counts `37 990, 48 406, 41 126`, plus
`alternating10`'s `22` minimal images and max acyclic path `26`) are verified by
`check_tables.py`.

## Honest Scope and Open Questions

Matching the `r2` report:
- Unrestricted classification of degree-`6` groups for arbitrary (non-prefix,
  non-Condition-(4)) finite maximal codes is **not** claimed.
- Realizing `Alt_d` (or another counterexample) in power-of-two degrees
  `d = 2^r ≥ 8` remains open.
- Independent human expert review has not yet been recorded.

## Module Layout

| File | Lines | Contents |
|---|---:|---|
| `FullCyclesInPrefixCodes/Defs.lean` | 304 | Core tactic-free definitions |
| `FullCyclesInPrefixCodes/ThreeCycleGen.lean` | 682 | Cauchy full cycles, order/transitivity bounds, 3-cycle generation |
| `FullCyclesInPrefixCodes/CodeFoundations.lean` | 1,386 | Kraft–McMillan, first returns, eq. (1) suffix condition, minimal images |
| `FullCyclesInPrefixCodes/LetterOrderBound.lean` | 370 | Double cyclic factorization (eq. (3)), `m ≥ 2d`, Condition (4) |
| `FullCyclesInPrefixCodes/FlowerAutomaton.lean` | 2,434 | Flower automaton, eq. (3) bridge, `isCodeGroupOf_firstReturns`, bifix/prefix §2.2 |
| `FullCyclesInPrefixCodes/BaseConstruction.lean` | 571 | Odd-`k` binary prefix family (`base`, `simple`, `symm`), eq. (2), letter orders |
| `FullCyclesInPrefixCodes/BaseGroup.lean` | 2,919 | Minimal image `F`, exact groups (`evenBlockGroup`, `Alt_{2k}`, `Sym_{2k}`), `k = 3` order 36 |
| `FullCyclesInPrefixCodes/DegreeFour.lean` | 3,842 | Degree 4 Theorem over `GF(4)` via char-2 dilation and binary digit lemma |
| `FullCyclesInPrefixCodes/AffineCondition.lean` | 1,579 | Condition (4) normalization, affine test (5), primitive solvable normal subgroup theorem |
| `FullCyclesInPrefixCodes/DegreeSixClass.lean` | 4,187 | `PGL(2,5)` arc-6 exclusion, three-pairs exclusion, two-triples & `Alt_6` classification |
| `FullCyclesInPrefixCodes/Indecomposability.lean` | 2,229 | `prefixDFA`, `parsedDFA`, self-contained composition dichotomy, Myhill–Nerode `minDFA`, witness criterion |
| `FullCyclesInPrefixCodes/BaseIndecomp.lean` | 427 | Accessibility, §13 witnesses, indecomposability for `simple` and `symm` |
| `FullCyclesInPrefixCodes/DegreeMultiply.lean` | 5,530 | Section 12 `2^r` degree multiplication (`expandedDFA`), exact `Alt_{2kq}`, §13 witnesses |
| `FullCyclesInPrefixCodes/Alternating10.lean` | 943 | 74-state `alternating10.csv` table, 22 minimal images, `Alt_{10}`, `m_a = m_b = 20` |
| `FullCyclesInPrefixCodes/MainCorollaries.lean` | 460 | Letter-order existence, Degree 4, Least degree 6, Cond (4), deg-6 prefix class, §14 |
| `FullCyclesInPrefixCodes/ExpandedIndecomp.lean` | 389 | `accDFA` restriction, `expanded_isCodeGroupOf`, `expanded_indecomposable`, §§12–13 main theorem |
| `FullCyclesInPrefixCodes.lean` | 27 | Umbrella re-export module |
| `Challenge.lean` / `Solution.lean` / `Audit.lean` | — | Palomar Comparator interface and full axiom audit |

## Reproducing Locally

```sh
lake exe cache get
LAKE_ARTIFACT_CACHE=false lake build Challenge
LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
LAKE_ARTIFACT_CACHE=false lake comparator --paranoid
sha256sum -c verification/PROOF_SHA256SUMS
```

See `verification/CLAIM_MAP.md` for the full claim-to-declaration map and
`verification/PORT.md` for recorded local verification receipts.

## License

Original Lean source files, documentation, and verification metadata are
licensed under **CC BY 4.0** (see `LICENSE.txt` and `THIRD_PARTY_NOTICES.txt`).
