# r2 port and verification

## Source and proof scope

The source is the standalone Lean `v4.33.1` supplement in public `r2` at commit
`b72b10628653266768f39461797789a2a8a12275`. It provides the proof closure for
all local formal claims of *A sharp four-word obstruction to positive code
completion*: Theorem 1(i)–(ii) (ordinary finite maximal completion and universal
obstruction to bijective positive decomposition), Theorem 1(iii) (minimum
cardinality four) conditional on the explicit `SmallCodeCompletion A`
hypothesis (Theorem 1 of Astra 6.2 / Christophe Cordero, 26 November 2026),
the factorization equivalence `1 - C = P (1 - A) S`, the six-letter cut
obstruction via `bababa`, Siyuan Li's 111-word binary completion
`C = 1 - Q₀ (1 - A) S₀` (adapted under the MIT License in
`FourWordCompletion/Li/`), alphabet enlargement preserving maximum length `15`,
unary alphabet necessity, minimality of the single negative coefficient `-1` at
`aaba` in `Q₀`, and consistency of decompositions through length five.
[Source supplement](https://github.com/egilburg/aimath/tree/b72b10628653266768f39461797789a2a8a12275/four_word_positive_code_completion/lean)

## Port steps

1. Pin Lean `v4.37.1` and the matching Mathlib commit
   `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, matching the shared public Lean
   branch manifest in `lake-manifest.json`.
2. Convert all Lean source files to the Lean 4 module system (`module`,
   `public import`, `@[expose] public section`). Every tracked `.lean` file is
   well below the 10,000-line limit (largest module:
   `FourWordCompletion/Series.lean` at 450 lines). Preserve the verbatim MIT
   copyright headers in all five `FourWordCompletion/Li/*.lean` files and note
   the added module-system lines alongside the namespace rename and public
   exposure of `Maximality.sandwich`. Preserve the full verbatim MIT license in
   both `THIRD_PARTY_NOTICES.txt` and `FourWordCompletion/Li/LICENSE-MIT.txt`.
3. Apply the minimal Lean `v4.37.1` / Mathlib `58f6e1a` updates:
   - In `FourWordCompletion/Completion.lean` (`liCode_isMaximalCode`), pass the
     predicate `(· ∈ Y)` explicitly to `Li.code_isMaximal` for Lean 4.37's
     `Set`/function separation.
   - In `FourWordCompletion/LiConstruction.lean`, replace deprecated `if_pos`
     and `if_neg` with `ite_eq_left` and `ite_eq_right` so the library builds
     with zero warnings.
   - In `FourWordCompletion.lean`, update the stale `Draft 1` and
     `FourWordCompletion/README.md` docstring references to `r2` and root
     `README.md`.
4. Author `Challenge.lean` (268 lines, 11,664 bytes, Mathlib-only imports,
   deliberate theorem `sorry`s only) with all 10 headline statements in
   namespace `FourWordCompletionPalomar`, importing `Mathlib.Algebra.Ring.Rat`
   so `List.sum` on `ℚ` resolves to `Rat.semiring` identically in `Challenge`
   and `Solution`. Implement the matching proved declarations in `Solution.lean`
   using short definitional bridge lemmas for `splits`, `seriesMul`,
   `seriesOne`, `seriesLetters`, `seriesChr`, `polyCoeff`, `polyQ0`, and
   `polyS0`. Enumerate all 10 endpoints in `comparator.json`.
5. Record v0.4 metadata in `formalization.yaml` with `sources[].relationship`
   (`formalizes` for `r2`, `adapts` for Siyuan Li, `background` for Astra 6.2 /
   Cordero and Berstel–Perrin–Reutenauer) and `related_formalizations` (`r2`
   Lean supplement, Siyuan Li's Lean proof, and Cordero's `MainTheorem.lean`).

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build and audit receipt

Verified on 2026-12-25 with Lean `v4.37.1` (compiler commit
`6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`:

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` (exit 0, 2,017 jobs, with
  only the 10 intentional theorem `sorry`s),
- `LAKE_ARTIFACT_CACHE=false lake build` (exit 0, 2,195 jobs, 0 errors and 0
  warnings outside `Challenge.lean`; initially rebuilt from an empty
  `.lake/build` directory and re-run after comment-only header updates in
  `FourWordCompletion/Li/*.lean`),
- `lake env lean -DwarningAsError=true Audit.lean` (exit 0, 59 transitive
  axiom checks covering all 49 original `r2` checks plus all 10
  `FourWordCompletionPalomar` Comparator endpoints; 57 depend only on a subset
  of `{propext, Classical.choice, Quot.sound}`, and 2 use no axioms:
  `FourWordCompletion.LiPoly.c0Words_card` and
  `FourWordCompletion.liCode_length_le`),
- `lake comparator --paranoid` (sandboxed with `bubblewrap`, exit 0; all 6
  kernels accepted the solution: Lean paranoid, `lean4lean` (7,817
  declarations), `nanoda`, `con-leche` (7,820 declarations, 17.8s, peak RSS
  0.77 GiB), `con-ron` (7,820 declarations), and Lean default).

Comment-stripped forbidden-token scan (`sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
`ofReduceBool`) returned 0 hits outside `Challenge.lean`; private-reference
scan returned 0 hits. An independent read-back review returned
`PASS WITH MINOR FINDINGS` (zero blocking issues), and all three minor items
(writing `verification/`, fixing the `FourWordCompletion.lean` docstring, and
noting module-system headers in `FourWordCompletion/Li/*.lean`) were resolved
before finalizing `PROOF_SHA256SUMS`.
