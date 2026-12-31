# Generating bifix codes in recurrent languages (`BifixTransformationsPalomar`)

[Report r3](https://github.com/egilburg/aimath/tree/bifix_transformations-r3/bifix_transformations) · [Claim map](verification/CLAIM_MAP.md) · [Verification](verification/PORT.md)

This project formalizes the answer to Perrin’s generation question for finite maximal bifix codes in recurrent factorial languages. It includes the criterion for a single transformation, the strict degree drop under uniform recurrence, and the construction from a promised target alone. The statements originated with Draft 2 of 31 December 2026. The claim map uses the public report’s numbering.

## Main results

[Challenge.lean](Challenge.lean) states the eight theorems. [Solution.lean](Solution.lean) proves them without importing the challenge. All eight passed the six-kernel comparison. [Audit.lean](Audit.lean) checks those results and 40 supporting declarations for dependencies on axioms.

1. `BifixTransformationsPalomar.counting_and_enclosures` — counting identity `f_X(v) = |v| + 1 - N_X(v)`, two-sided coverage at maximum codeword length, existence of a bi-infinite word `α` for `F`, constant cell coverage `d`, and the strict-enclosure identity `E_X(a, b) + f_X(α[a..b)) = d`.
2. `BifixTransformationsPalomar.inverse_construction_and_tests` — existence of a longest strict internal codeword `w` for `X ≠ A^d ∩ F`, `f_X(w) < d`, no-inversion among strict enclosures, left/right assignment tests (`f_X(α[h..j)) = d` and `f_X(α[i..l)) = f_X(w) + 1`), context independence, and exact inverse recovery `M_w(B) = X` from `B = predecessorSet X d w`.
3. `BifixTransformationsPalomar.single_move_theorem` — `w ∈ B` remark (`M_w(B) = B \ {w}`), bifixness of `M_w(B)` even if infinite, path decomposition identity `f_Y(v) + q(v) = f_B(v)` and `q(w) = 1`, `G₀* w = w D₀*`, the Single-Move Theorem (`Y` finite, `F`-maximal bifix of degree `d` iff `w D₀* ∩ F` is finite), containment along any valid move, and the uniformly recurrent degree-preservation characterization (both the full conjunction and degree `d` alone hold iff `F ⊈ Fac(G₀*)` when `G₁, D₁` are nonempty).
4. `BifixTransformationsPalomar.generation_theorem` — the `F = {[]}` edge case (`d = 1`, `T = ∅ = A^1 ∩ F`), generation of every finite `F`-maximal bifix code `T` of degree `d` from `A^d ∩ F` through finite `F`-maximal bifix codes of degree `d` with all intermediate words in `Fac^+(T)`, and the quadratic upper bound `∑_{x ∈ T} C(|x| - 1, 2)` on *every* valid sequence from `A^d ∩ F` to `T`.
5. `BifixTransformationsPalomar.effective_algorithm_and_potential` — potential bound `P(T) ≤ ∑_{x ∈ T} C(|x| - 1, 2)`, nonempty factor count bound `|S| ≤ n(n + 1)/2` for `n = totalLen TL`, `degreeC TL = d`, soundness/termination of the computable target-only procedure `targetMoveSeqC TL` (zero membership queries to `F`), and abstract cost bound `(targetMoveSeqWithCost TL).2 ≤ 128 * (n + 1) ^ 9` with `(targetMoveSeqWithCost TL).1 = targetMoveSeqC TL`.
6. `BifixTransformationsPalomar.fibonacci_example` — in the Fibonacci factor language over `Fin 2` (`0 = a`, `1 = b`), `B = {aa, ab, ba}` and `w = a` yield `{a, bab, baab}` in one modified move (the unstarred move drops `baab`). No single valid move with `G₀ = ∅` from *any* finite `fibLang`-maximal bifix code of degree 2 produces `T`, and no finite sequence of valid moves with `G₀ = ∅` (`ValidZeroG0Chain`) leads from `B` to `T`.
7. `BifixTransformationsPalomar.periodic_overlapping_cuts_example` — in `Fac((0001)^ℤ)`, `X = {00, 010001, 100010}` (degree 4) and `w = 00` have overlapping cuts at offsets 2 and 3 in `010001` (and no mark in `100010`), yielding predecessor `B = {0100, 000, 001, 100010}` of degree 4 with `M_{00}(B) = X` and `01001 ∉ F`.
8. `BifixTransformationsPalomar.unrestricted_proposition_counterexamples` — (1) infinite output in `{a, b}*` for `B = {aa, ab, ba, bb}`, `w = a`; (2) uniformly recurrent strict inequality in `Fac((aab)^ℤ)` (every length-`m` factor occurs in every length-`m + 2` block) with `B = {aab, abaa, ba}` (degree 3), `w = a`, `G₀ = {aba}`, `D₀ = {baa}`, nonempty `G₁ = {b}` and `D₁ = {ab}`, `Fac(G₀*) = F`, infinite `w D₀* ∩ F`, and finite `F`-maximal bifix output `Y = {a, baab}` of degree `2 < 3`.

### Interpreting the algorithmic bound

The [verification notes](verification/PORT.md#interpretation-of-the-bound-in-8) correct the description of traversal costs in two source comments.

In item 5 the returned pivot lists agree exactly. The second component of `targetMoveSeqWithCost` is a sum of abstract charges. For example, an implementation can recompute both list lengths on each failed offset test even when that test costs one in the counter. The report gives a separate polynomial-time argument for the direct scans. The formal bound does not count machine instructions or every list traversal.

## Package layout

- `Challenge.lean` — standalone Mathlib-only problem statement and 8 deliberate `sorry` stubs.
- `Solution.lean` — proves all 8 Comparator endpoints from the stated hypotheses.
- `Audit.lean` — `#check` and `#print axioms` audit of 40 internal declarations plus all 8 Comparator endpoints (48 total).
- `BifixTransformations.lean` — root module re-exporting the library.
- `BifixTransformations/Defs.lean` — mathematical definitions matching those in `Challenge.lean`.
- `BifixTransformations/Basics.lean` — slice/biSlice helpers, counting identity, coverage, bi-infinite realization, cell coverage, and enclosure identity.
- `BifixTransformations/Inverse.lean` — choosing `w`, no-inversion, assignment tests, splitting/reassembly, context independence, `predecessorSet`, and exact inverse `M_w(B) = X`.
- `BifixTransformations/SingleMove.lean` — quotient lemmas, bifixness of `M_w(B)`, path decomposition eq. (5), Single-Move Theorem, containment, `G₀* w = w D₀*`, parse-count monotonicity, and uniformly recurrent degree-preservation iff (both full conjunction and degree alone).
- `BifixTransformations/Generation.lean` — `F = {[]}` edge case, potential bound, monotonicity and quadratic bound on every valid sequence, Generation Theorem, nonempty factor bound `n(n + 1)/2`, computable target-only algorithm soundness, and abstract cost bound `≤ 128 * (n + 1) ^ 9`.
- `BifixTransformations/Examples.lean` — Fibonacci example (including universal single-move and `ValidZeroG0Chain` non-generation), periodic overlapping-cuts example, and both counterexamples.
- `comparator.json` — standard Palomar Comparator manifest.
- `formalization.yaml` — Palomar `v0.4` metadata.
- `verification/` — `CLAIM_MAP.md`, `PORT.md`, and `PROOF_SHA256SUMS`.

## Verification commands

Use Lean `v4.37.1` on Linux with `bubblewrap`, Git and the dependencies pinned by `lake-manifest.json`. Run in this folder as a non-root user in a fresh checkout. Keep the dependencies and move the first local build aside before the full build.

```bash
export LAKE_ARTIFACT_CACHE=false
lake build Challenge
mv .lake/build .lake/challenge-build
lake build
lake env lean -DwarningAsError=true Audit.lean
lake comparator --paranoid
sha256sum -c verification/PROOF_SHA256SUMS
```

The eight deliberate theorem holes in the statement file produce warnings. No proof depends on them. See [the verification notes](verification/PORT.md) for the checks and their scope.
