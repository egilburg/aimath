# Preimage ranks of syntactic groups (`SyntacticGroupPreimageRanksPalomar`)

Unconditional Lean `v4.37.1` (module-system) formalization of *Preimage ranks of
syntactic groups: A counterexample and a sharp bound for finite prefix codes*
(r1, 26 December 2026), disproving the rank conjecture in Perrin–Rindone,
*On syntactic groups* (2003), equation (1).

- **Toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **License:** CC BY 4.0 (`LICENSE.txt`; see `THIRD_PARTY_NOTICES.txt`)
- **Axioms:** contained in `{propext, Classical.choice, Quot.sound}`
- **Sorry count:** 0 outside the deliberate theorem holes in `Challenge.lean`

The `section_*` names count only mathematical sections. They correspond to
Sections 2–5 of r1. See the [claim map](verification/CLAIM_MAP.md).

## Main results

All 8 headline theorems are unfolded directly from Mathlib primitives in
`Challenge.lean`, proved unconditionally in `Solution.lean`, and listed in
`comparator.json`:

1. `section_1_syntactic_monoid_and_faithful_action` — Syntactic congruence
   characterization, finiteness of the trim minimal decoder and `im e`, unique
   accepting state, faithful permutation action of the maximal subgroup `H_e` on
   `im e`, and subgroup closure.
2. `section_2_five_word_counterexample` — Binary bifix code
   `X = {a^7, ba^3, aba, a^2ba^2, a^3b}`, minimal 7-state decoder on `ZMod 7`,
   idempotent `e = φ(z)` with `I = {0, 1, 2}`, `H_e = S_I ≅ S_3`, folded
   7-vertex 9-edge graph, `K_H = ⟨t, u, v⟩` with free basis
   `{a^7, ba^{-4}, aba^{-5}}` and invertible basis change to `{t, u, v}`,
   `r_H = 3`, and `n - 1 = 4 < 6 = d(r_H - 1)`.
3. `section_3_graph_rank_and_schreier` — Nielsen–Schreier freeness of all
   subgroups of a free group, uniqueness of finite free rank, directed-loop
   generation and spanning-tree rank bound `r ≤ E + 1 - V` (equality for folded
   graphs), and Schreier's index-rank formula `(r : ℤ) - 1 = [H : K] * (s - 1)`.
4. `section_3_prefix_code_upper_bound` — Existence of a trim minimal decoder and
   the sharp upper bound
   `(r_G : ℤ) - 1 ≤ [H : G] * Nat.choose (n - 1) d ≤ [S_d : G] * Nat.choose (n - 1) d`
   for every nonempty finite prefix code of size `n`, every idempotent with
   `d = |im e| > 0`, and every subgroup `G ≤ H_e`.
5. `section_3_minimality_corollary` — Noncyclic `H_e` requires `d ≥ 3`; for
   `d = n - 1` (`r_H ≤ 2`) and `d > n - 1` (`r_H ≤ 1`), `n - 1 ≥ d(r_H - 1)`
   holds, so `n = 5` is minimal for prefix counterexamples where the
   tested group `G = H_e` is itself a noncyclic maximal subgroup.
6. `section_4_simultaneous_sharpness_family` — For every `m ≥ 2`, the binary
   bifix code `X_m = {b^m} ∪ {b^i a b^{m-1-σ(i)} : i ∈ ZMod m}` of size `m + 1`
   attains equality simultaneously for every nonempty `I ⊆ ZMod m` (`1 ≤ d ≤ m`)
   and every `G ≤ S_I`, with `K_G = ψ⁻¹(B_G)` and
   `(r_G : ℤ) - 1 = [F(a,b) : K_G] = [S_D : B_G] = Nat.choose m d * [S_I : G]`.
7. `section_4_x4_instance` — Concrete instantiation `X_4` (`m = 4, d = 3, H = S_3,
   r_H = 5, 4 < 12`).
8. `section_4_boundary_sharpness` — Boundary cases `m = d = 1` (`{a, b}`,
   `r_H = 2`) and `d > m ≥ 0` (`{a^d, b_1, ..., b_m}`, `r_H = 1`).

## Package layout

- `Challenge.lean` — Mathlib-only definitions and 8 deliberate `sorry` stubs.
- `Solution.lean` — Unconditional proofs of all 8 Comparator endpoints.
- `Audit.lean` — Type and transitive-axiom audit of 25 internal lemmas + all 8
  Comparator endpoints (33 declarations total).
- `SyntacticGroupPreimageRanks.lean` — Root module barrel.
- `SyntacticGroupPreimageRanks/Defs.lean` — Exact mirror of `Challenge.lean`
  definitions.
- `SyntacticGroupPreimageRanks/FreeGroupGraph.lean` — Reduced words, spanning
  trees (Zorn's lemma), loop generation, folded injectivity, Nielsen–Schreier,
  and Schreier's formula.
- `SyntacticGroupPreimageRanks/DecoderBasics.lean` — Partial deterministic
  automata, canonical proper-prefix decoder, double-counted branch sum,
  minimality properties, syntactic congruence, faithful local action, and the
  `d`-subset SCC loop lemma.
- `SyntacticGroupPreimageRanks/UpperBound.lean` — Elementary symmetric
  inequality, subgroup index bound `[K_H : K_G] ≤ [H : G]`, main upper bound,
  and minimality corollary.
- `SyntacticGroupPreimageRanks/Counterexample.lean` — Five-word binary bifix
  counterexample.
- `SyntacticGroupPreimageRanks/Sharpness.lean` — Simultaneous sharpness family
  `X_m`, `X_4` instance, and boundary codes.
- `verification/CLAIM_MAP.md`, `verification/PORT.md`,
  `verification/PROOF_SHA256SUMS` — Alignment and verification receipts.

## Reproducing verification

```bash
LAKE_ARTIFACT_CACHE=false lake build Challenge
rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
LAKE_ARTIFACT_CACHE=false lake comparator --paranoid
sha256sum -c verification/PROOF_SHA256SUMS
```

## Scope note

The open arbitrary-code extension mentioned at the end of Section 5 (extending
the prefix-code upper bound to arbitrary finite codes beyond prefix codes) is
not proved in the report and is out of scope here.
