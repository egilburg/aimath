# Claim Map: `SyntacticGroupPreimageRanksPalomar`

Maps the main results in *Preimage ranks of syntactic groups: A
counterexample and a sharp bound for finite prefix codes* (r1, 26 December
2026) to its Lean `v4.37.1` declarations and Palomar Comparator targets.

The disclosure is Section 1 in r1. The Lean names count only mathematical sections.
For example, `section_3_minimality_corollary` corresponds to Section 4 and
concerns the inequality for the maximal group itself (`G = H_e`).

## Comparator targets (`comparator.json`)

| # | r1 section | Mathematical claim | Comparator target (`SyntacticGroupPreimageRanksPalomar.*`) | Proof module |
|---|---|---|---|---|
| 1 | Section 2 | Trim minimal decoder realizes the syntactic congruence of `X*`; `Q` and `I = im e` are finite; unique accept state `start`; the fixed points of `e` are exactly `I`; `H_e` acts faithfully by permutations on `I` forming a subgroup of `Sym(I)` (also covers `X = ∅`) | `section_1_syntactic_monoid_and_faithful_action` | `DecoderBasics.lean`, `Solution.lean` |
| 2 | Section 3 | `X = {a^7, ba^3, aba, a^2ba^2, a^3b}` is a 5-word binary bifix code; minimal 7-state decoder on `ZMod 7`; `e = φ(u^2v^2)` with `I = {0,1,2}` (`|I| = 3`); `H_e = S_I ≅ S_3`; folded 7-vertex 9-edge graph; `K_H = ⟨t, u, v⟩` equals closed-walk subgroup; free basis `{a^7, ba^{-4}, aba^{-5}}` and invertible change to `{t, u, v}`; `r_H = 3`; `4 < 6` | `section_2_five_word_counterexample` | `Counterexample.lean` |
| 3 | Section 4 (Loop labels and rank) | Every subgroup of `FreeGroup α` is free (Nielsen–Schreier via Zorn spanning tree on coset graph); finite free rank uniqueness; directed loops generate closed-walk labels in strongly connected finite graphs; `r ≤ E + 1 - V` with equality when folded; Schreier's index-rank formula `(r : ℤ) - 1 = k * (s - 1)` | `section_3_graph_rank_and_schreier` | `FreeGroupGraph.lean` |
| 4 | Section 4 (Theorem) | Existence of a trim minimal decoder for any nonempty finite prefix code `X`; for any trim minimal decoder, idempotent `e` with `d = |im e| > 0`, and `G ≤ H_e`, `(r_G : ℤ) - 1 = [K_H : K_G] * (r_H - 1)`, `[K_H : K_G] ≤ [H : G]`, and `(r_G : ℤ) - 1 ≤ [H : G] * C(n - 1, d) ≤ [S_d : G] * C(n - 1, d)` | `section_3_prefix_code_upper_bound` | `DecoderBasics.lean`, `UpperBound.lean` |
| 5 | Section 4 (Minimality) | Noncyclic `H_e` implies `d ≥ 3`; `d = n - 1` implies `r_H ≤ 2` and `d(r_H - 1) ≤ n - 1`; `d > n - 1` implies `r_H ≤ 1` and `d(r_H - 1) ≤ n - 1`; any prefix counterexample with `G = H_e` and noncyclic `H_e` has `3 ≤ d < n - 1` and `n ≥ 5` | `section_3_minimality_corollary` | `UpperBound.lean` |
| 6 | Section 5 (Sharpness family) | For every `m ≥ 2`, `X_m = {b^m} ∪ {b^i a b^{m-1-σ(i)} : i ∈ ZMod m}` is bifix of size `m + 1`; minimal `(2m - 1)`-state decoder; `L = ab^{m-2}v^2bv` deletes mark `1` and fixes all other marks; for every nonempty `I ⊆ ZMod m` and every `G ≤ S_I`, `e = φ(z)` is idempotent with image `I`, `H_e = S_I`, `K_G = ψ⁻¹(B_G)`, and `(r_G : ℤ) - 1 = [F(a,b) : K_G] = [S_D : B_G] = C(m, d) * [S_I : G]` | `section_4_simultaneous_sharpness_family` | `Sharpness.lean` |
| 7 | Section 5 (`X_4` instance) | Explicit `X_4 = {b^4, ab^2, bab^3, b^2ab, b^3a}` has size 5, is bifix, and attains `d = 3`, `H_e = S_3`, `r_H = 5`, `4 < 12` | `section_4_x4_instance` | `Sharpness.lean` |
| 8 | Section 5 (Boundary cases) | For `m = d = 1`, `{a, b}` is bifix of size 2 with `r_H = 2`; for all `d > m ≥ 0`, `{a^d, b_1, ..., b_m}` is bifix of size `m + 1` with `d`-state cycle decoder, `K_H = ⟨a⟩`, and `r_H = 1` (`1 - 1 = 0 = C(m, d)`) | `section_4_boundary_sharpness` | `Sharpness.lean` |

## Modeling notes

- Binary alphabets are encoded as `Fin 2` (`0 = a`, `1 = b`); boundary alphabets
  use `Fin (m + 1)` (`0 = a`, `j.succ = b_{j+1}`), avoiding `String` and `Char`.
- Finite free rank `HasFreeRank K r` is defined directly as
  `Nonempty (K ≃* FreeGroup (Fin r))`, and uniqueness is proved via
  `Nat.card (K →* Multiplicative (ZMod 2)) = 2 ^ r`.
- The upper bound and Schreier formula are stated in `ℤ` (`(r_G : ℤ) - 1`),
  which also holds verbatim in the degenerate case `r_H = 0` (`e = id` with no
  nonempty word permuting all states, e.g. `X = {ab, b}`).
- For `sharpPsi`, right-action multiplication is encoded via
  `(Equiv.Perm (ZMod m))ᵐᵒᵖ`, so `b ↦ op ρ` and `a ↦ op (ρ * σ)` gives the
  exact right action `x ↦ σ(x) + 1`.
- The arbitrary-code extension mentioned as an open remark at the end of
  Section 5 is outside the scope of r1 and is not formalized.
