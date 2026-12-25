# r4 port and verification

## Source and proof scope

The source is the standalone Lean `v4.33.1` supplement in public `r4` at commit
`eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81`. It provides the focused 25-module
proof closure for all formal claims of *Minimum-Rank and Mortality Bounds for
Finite Real Matrix Monoids*: Theorem 2.1 (real and rational minimum-rank bounds
`B(n, s)`, mortality specialization `B(n, 0)`, boundary identities, and eq. (1)
comparing against `r2`), Theorem 6.1 (real and rational planar mortality upper
bound `4` and the explicit integer attaining pair `(R, P)`), Theorem 7.1
(general invariant-flag additive bound, prescribed `(k_1, k_2)` small-factor
bound `k_1 + 4 k_2`, and linear `2 dim(E)` bound), Proposition 7.2 (sharp
independent integer block systems of dimension `k_1 + 2 k_2` with exact
threshold `k_1 + 4 k_2`, plus real irreducibility of the planar rotation block),
Proposition 8.1 (bounded individually periodic planar counterexample), and
Theorem 9.1 (valid nonempty minimum-rank straight-line program existence over
`ℝ` and `ℚ`, monoid evaluation correctness, and exact cubic gate formula
`n^3 + n^2 + 3n + 1`).
[Source supplement](https://github.com/egilburg/aimath/tree/eb0992eb84a3eb2ccb7fd224e2fc486fea9d6f81/mortality/lean)

## Port steps

1. Pin Lean `v4.37.1` and the matching Mathlib commit
   `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, matching the shared public Lean
   branch manifest in `lake-manifest.json` (package name
   `FiniteMonoidMortalityPalomar`).
2. Convert all 25 `FiniteMonoidMortality/*.lean` modules to the Lean 4 module
   system (`module`, `public import`, `@[expose] public section`) and add the
   root module `FiniteMonoidMortality.lean` re-exporting all 25 modules. Every
   tracked `.lean` file is well below the 10,000-line limit (largest module:
   `Challenge.lean` at 344 lines; largest library module:
   `FiniteMonoidMortality/MortalitySLP.lean` at 232 lines).
3. Apply the minimal Lean `v4.37.1` / Mathlib `58f6e1a` updates:
   - In `FiniteMonoidMortality/MinimalRankCompression.lean`: move `matrixWord`
     above `variable {F A ι : Type*}` so its universe parameters `{u_1, u_2, u_3}`
     match `Challenge.lean` identically for Comparator; replace `rfl` and
     `Matrix.rank` simp calls with `Matrix.finrank_range_mulVecLin`.
   - In `FiniteMonoidMortality/ImprovedMortalityBound.lean`,
     `MinimumRankBound.lean`, and `MortalitySLP.lean`: update
     `Nat.strong_induction_on` branch name `| h r ih =>` to `| ind r ih =>`.
   - In `FiniteMonoidMortality/ShortQuadraticObservation.lean`,
     `FiniteDimensionDetection.lean`, and `FlagMortality.lean`: update
     deprecated `Mathlib.Data.Real.Basic` → `Mathlib.Basic.Real.Basic` and
     `Module.End.mul_apply` → `mul_apply_eq_comp`.
   - Clean Lean `v4.37.1` deprecation and linter warnings (`if_neg` →
     `ite_eq_right`, `dif_pos` → `↓reduceDIte`, `letI`/`haveI` → `let _` /
     `have _`, `omit [Fintype I]`, unused `simp` arguments, unnecessary `simpa`
     and `<;>`) in `BoundedMortality.lean`, `RankOneSandwich.lean`,
     `FlagMortality.lean`, `MortalityExtremizer.lean`, `LinearMortality.lean`,
     `BlockMortality.lean`, `FlagQuotientMortality.lean`, and
     `SharpFactorExamples.lean` so the library builds with zero warnings.
4. Author `Challenge.lean` (344 lines, 16,289 bytes, Mathlib-only imports,
   deliberate theorem `sorry`s only) with all 24 vocabulary definitions in
   `FiniteMonoidMortality` and all 18 headline statements in
   `FiniteMonoidMortalityPalomar`. Implement the matching proved declarations
   in `Solution.lean` directly from `FiniteMonoidMortality` (strengthening
   `mortalitySLPGateBound_le_cubic` to the exact equality
   `mortalitySLPGateBound n = n^3 + n^2 + 3*n + 1` displayed in Theorem 9.1).
   Enumerate all 18 endpoints in `comparator.json`.
5. Record v0.4 metadata in `formalization.yaml` with audited
   `sources[].relationship` (`formalizes` for `r4`; `adapts` for `r2`,
   Almeida–Steinberg 2009, Černý 1964, and Protasov–Voynov 2017; `background`
   for Kiefer–Ryzhikov 2026, Ryzhikov 2024, and Kiefer–Ryzhikov 2025) and
   `related_formalizations` (`r4` Lean 4.33.1 supplement).

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build and audit receipt

Verified on 2026-12-25 with Lean `v4.37.1` (compiler commit
`6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`:

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` (exit 0, 4,725 jobs, with
  only the 18 intentional theorem `sorry`s),
- `LAKE_ARTIFACT_CACHE=false lake build` from an empty `.lake/build` directory
  (exit 0, 4,975 jobs, 0 errors and 0 warnings outside `Challenge.lean`),
- `lake env lean -DwarningAsError=true Audit.lean` (exit 0, 46 transitive
  axiom checks covering all 23 original `r4` `Audit.lean` checks, 5 core
  structural lemmas from Sections 3–5, and all 18 `FiniteMonoidMortalityPalomar`
  Comparator endpoints; every declaration depends only on a subset of
  `{propext, Classical.choice, Quot.sound}`),
- `lake comparator --paranoid` (sandboxed with `bubblewrap`, exit 0; all 6
  kernels accepted the solution: Lean paranoid, `lean4lean` (28,186
  declarations), `nanoda`, `con-leche` (28,189 declarations, 11.3s check,
  peak RSS 0.25 GiB), `con-ron` (28,189 declarations), and Lean default).

Comment-stripped forbidden-token scan (`sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
`ofReduceBool`) returned 0 hits outside `Challenge.lean`; private-reference
scan returned 0 hits. An independent read-back review returned
`PASS WITH MINOR FINDINGS` (zero blocking issues), and all three minor items
(fixing the package name in `lake-manifest.json`, writing `verification/PORT.md`
and `verification/PROOF_SHA256SUMS`, and tightening `r4/r5` wording to `r4`)
were resolved and re-verified before locking `PROOF_SHA256SUMS`.
