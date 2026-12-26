# Port Notes: `sharp_cubic_code_completion` (`r4` `v4.33.1` → `r5` `v4.37.1`)

This document records the migration of the standalone `r4` Lean `v4.33.1`
supplement (`3d1cfcc03bea640b53a638fc6eecd17f1d61c335`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`) to the standalone Palomar-compliant
Lean `v4.37.1` format (Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).

## Module-System Layout and Reuse

- Total `.lean` files: **43** (`90,593` lines, down from `43` files / `106,565` lines in `r4`).
- Every `.lean` file begins with a `module` header and stays well below the
  10,000-line per-file source cap.
- Largest `.lean` file: `SharpCubicCodeCompletion/Cap2PolyTime.lean` (`6,833` lines, `359,673` bytes).
- **22 prerequisite `.lean` modules reused verbatim** from the already-ported
  `v4.37.1` `complexity_of_finite_maximal_code_inclusion` project:
  - `BinaryNonfreeFactorization/{Binary,Defs}.lean` (2)
  - `BoundedCodeFactors/{Converse,Mass,Series,TM2Compiler}.lean` (4)
  - `ReutenauerFactorization/{Corollaries,FPS,FlowerAutomaton,GaussLemma,MainTheorem,MinimalIdeal,PolyDivision}.lean` (7)
  - `ComplexityFMCInclusion/{BinaryConstruction,CookLevinCNF,CookLevinMicro,FiberLemma,Order30Core,SourceHardness,TM2AlgorithmsBase,TM2Algorithms,TM2PolyCore}.lean` (9)
- **Resolution of both >10,000-line legacy `r4` files:**
  - `BoundedCodeFactors/PolyTime.lean` (`11,248` lines, `624,591` bytes) was
    replaced by the modularized `BoundedCodeFactors/TM2Compiler.lean` (`907`
    lines, `47,044` bytes).
  - `ComplexityFMCInclusion/TM2Algorithms.lean` (`11,436` lines, `593,119`
    bytes) was split into `TM2AlgorithmsBase.lean` (`4,990` lines, `238,708`
    bytes) and `TM2Algorithms.lean` (`6,485` lines, `354,766` bytes).
- **Unused legacy `r4` files dropped:**
  - `BoundedCodeFactors/Counterexample.lean` (`5,448` lines, `276,345` bytes)
  - `BinaryNonfreeFactorization/FourLetter.lean` (`1,138` lines, `47,057` bytes)
  - `BinaryTransfer/Stability.lean` (`301` lines, `12,314` bytes)
- **18 project files ported to Lean `v4.37.1` `module` syntax**
  (`@[expose] public section` and updated Mathlib API names):
  - `ShorAndStrongTriangle/{Cap4Foundations,CyclicTiling,BayonetWitnesses,BayonetCBC}.lean` (4)
  - `SharpCubicCodeCompletion/{CoreDefs,IntervalFactorization,CubicStructure,UnarySolver,BalancedCharts,RunsCutoff,TransportOrder,Cap3Decidability,Singletons,Cap2PolyTime,Cap3Hardness,VarAlphaCap3NP}.lean` (12)
  - `SharpCubicCodeCompletion.lean` and `ReviewChecks.lean` (2)
- **Palomar Comparator entry points created:**
  - `Challenge.lean` (`694` lines, `33,404` bytes): Mathlib-only imports,
    tactic-free definitions, no `String` or `Char.ofNat` primitives, and 19
    theorem statements with deliberate `sorry`s.
  - `Solution.lean` (`1,464` lines, `69,329` bytes): byte-identical `18,434`-byte
    vocabulary section, private bridge lemmas, and `sorry`-free proofs of all 19
    Comparator endpoints.
  - `Audit.lean` (`235` lines, `14,141` bytes): checks all 101 declarations
    (`19` Comparator endpoints + `78` original `r4` `Audit.lean` declarations +
    `4` `ReviewChecks.lean` declarations).

## Key API & Statement Adjustments

- `ShorAndStrongTriangle/CyclicTiling.lean`: replaced deprecated
  `Finsupp.coe_finsetSum` with `FunLike.coe_sum` / `Finset.sum_apply` /
  `Finset.sum_ite_eq`.
- `ShorAndStrongTriangle/Cap4Foundations.lean` and
  `SharpCubicCodeCompletion/BalancedCharts.lean`: avoided `Polynomial.coeff_add`
  firing on `Pi` `+`; updated `if_pos`/`if_neg`/`dif_pos`/`dif_neg` to
  `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right`.
- `SharpCubicCodeCompletion/*.lean`: exposed module-internal helper definitions
  needed across `@[expose] public section` boundaries, updated `Nat.strong_induction_on`
  binder names, prefixed 6 colliding helper names in `VarAlphaCap3NP.lean` with
  `varAlpha_`, and cleared all compiler/linter warnings.
- `theorem_1_sharp_cap2_multiword`: aligned with `sharp_cap2_multiword_order_2H`
  in `TransportOrder.lean` (`{a^H bb, bb a^{H-1}}`, with `2 ≤ H` guarding the
  minimality clause).

## Read-Back Review Scope Disclosures

Independent read-back review against the `r4` manuscript and original
`Audit.lean` confirmed alignment of `Challenge.lean`, `Solution.lean`,
`Audit.lean`, and `comparator.json`, and noted five exact scope distinctions
documented in `Challenge.lean` docstrings, `README.md`, `CLAIM_MAP.md`, and
`formalization.yaml`:

1. `theorem_1_decidable_reconstruct` states finite-witness existence in `Prop`
   without a `Computable` predicate. Part B checks `solveCap3_sound`,
   `solveCap3_isSome_iff`, `solveCap3Alpha_sound`, `solveCap3Alpha_isSome_iff`
   and `decidable_hasCapCompletion3`.
2. `lemma_5_unary_row_criterion` states equivalence between finite-set and
   bounded nodup-list solutions. Part B checks `lem_unary_row` and
   `solveUnaryRow_sound` for `solveUnaryRow`.
3. `lemma_4_balanced_positivity_and_orientation` matches `lem_structure`;
   `eq_gap_layers` is audited in `Audit.lean` Part B, and reversal/swap
   orientation for balanced factorizations appears in
   `lemma_6_balanced_chart_complete`.
4. `lemma_6_balanced_chart_sound` omits `cf.P = bc.toPFinset ∧ cf.Q = bc.toQFinset`,
   which are proved in `BalancedChart.toCubicCompletion` and audited in
   `Audit.lean` Part B.
5. `theorem_1_sharp_cap2_multiword` carries the `2 ≤ H` guard on its minimality
   clause, matching `sharp_cap2_multiword_order_2H`.

## Local Verification Receipts (2026-12-26, Linux x86_64)

- `LAKE_ARTIFACT_CACHE=false lake build Challenge`: exit `0`, `2,863` jobs,
  `19` warnings (all intentional theorem `sorry`s in `Challenge.lean`), `0`
  errors.
- `LAKE_ARTIFACT_CACHE=false lake build`: exit `0`, `6,890` jobs, `0` errors,
  `0` warnings outside `Challenge.lean` (`19` intentional theorem `sorry`s in
  `Challenge.lean`).
- `lake env lean -DwarningAsError=true Audit.lean`: exit `0`, `0` errors, `0`
  warnings, `101` transitive axiom checks. Of these, `100` use exactly
  `{propext, Classical.choice, Quot.sound}`. The remaining declaration,
  `SharpCubicCodeCompletion.isMaximalCode_reverse_general`, uses only
  `propext` and `Quot.sound`. None uses `sorryAx`.
- Sandboxed `LAKE_ARTIFACT_CACHE=false lake comparator --paranoid`: exit `0`,
  `696s` wall time (`Your solution is okay!`), peak system memory `1,667 MiB`,
  peak swap `26 MiB`, peak tracked kernel RSS `592.5 MiB` (`leanchecker`).
  All 6 independent kernels accepted:
  - `Lean paranoid` (`leanchecker-par`, peak sampled RSS `578.2 MiB`)
  - `lean4lean` (`33,545` declarations, peak sampled RSS `463.9 MiB`)
  - `nanoda` (`nanoda_bin`, peak sampled RSS `417.3 MiB`)
  - `con-leche` (`33,548` declarations, parse `4.6s`, check `43.8s`, self-reported peak RSS `0.39 GiB`, sampled `295.3 MiB`)
  - `con-ron` (`33,548` declarations, peak sampled RSS `311.7 MiB`)
  - `Lean default` (`leanchecker`, peak sampled RSS `592.5 MiB`)
- Note: `con-leche` and `con-ron` each reported hoisting `Nat.mul._f` and
  `Nat.mul` ahead of the pinned `Nat` operations they ground, and accepted all
  `33,548` declarations with `--verified`.
- Static scans: `0` forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, `implemented_by`, `partial`) outside `Challenge.lean`; `0` private
  repository/path references; `0` `String`/`Char.ofNat` declarations in
  `Challenge.lean`.

## Release review

The first isolated Challenge build preceded five comment edits. A fresh
isolated build of the final Challenge passed with the same 19 intentional
warnings at the locations in the full build and Comparator logs. The
published proof pin preserves all original inputs. The subsequent metadata
correction aligns the manifest’s descriptive root name with `lakefile.toml`.
All nine dependency entries and all Lean sources are unchanged.
