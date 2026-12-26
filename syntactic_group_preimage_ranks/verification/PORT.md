# Port and verification

## Source and proof scope

This standalone Lean `v4.37.1` project formalizes *Preimage ranks of syntactic groups: A counterexample and a sharp bound for finite prefix codes* (Draft 1, 26 December 2026) directly in the Lean `v4.37.1` module system following the shared public Lean format.

Scope (100% unconditional):
- **Section 1 (Syntactic monoid, minimal decoder, and faithful local action)** — exposed as `section_1_syntactic_monoid_and_faithful_action` (covering arbitrary alphabet types `α`, including the empty code `X = ∅`).
- **Section 2 (Five-word binary bifix counterexample)** — `X = {a^7, ba^3, aba, a^2ba^2, a^3b}` with minimal 7-state decoder, `e = φ(u^2v^2)` with `I = {0,1,2}`, `H_e = S_I ≅ S_3`, folded 7-vertex 9-edge graph, `K_H = ⟨t, u, v⟩`, free basis `{a^7, ba^{-4}, aba^{-5}}`, invertible change of basis to `{t, u, v}`, `r_H = 3`, and `4 < 6`, exposed as `section_2_five_word_counterexample`.
- **Section 3.1 (Graph loop generation, free basis, Nielsen–Schreier, and Schreier's formula)** — exposed as `section_3_graph_rank_and_schreier`.
- **Section 3 (Main Theorem — sharp upper bound for finite prefix codes)** — `(r_G : ℤ) - 1 ≤ [H : G] * C(n - 1, d) ≤ [S_d : G] * C(n - 1, d)` including `d > n - 1` and `r_H = 0`, exposed as `section_3_prefix_code_upper_bound`.
- **Section 3 (Minimality Corollary)** — `n = 5` is smallest among prefix counterexamples with a noncyclic maximal subgroup, exposed as `section_3_minimality_corollary`.
- **Section 4 (Simultaneous sharpness family `X_m` for every `m ≥ 2`, concrete `X_4` instance, and boundary sharpness cases `m = d = 1` and `d > m ≥ 0`)** — exposed as `section_4_simultaneous_sharpness_family`, `section_4_x4_instance`, and `section_4_boundary_sharpness`.
- 25 key internal structural lemmas across all mathematical sections audited alongside the 8 Comparator endpoints in `Audit.lean` (33 declarations total).
- 100% of declarations are unconditionally proved with zero external hypotheses and zero custom axioms.

## Architecture and packaging

1. Pin Lean `v4.37.1` and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with a committed `lake-manifest.json`.
2. Structure all 10 tracked `.lean` source files in Lean's module system (`module`, `public import`), with `@[expose] public section`, keeping every file well below the 10,000-line limit (largest file: `Sharpness.lean` at 1,930 lines; total: 8,093 lines across 10 files).
3. Place the unfolded mathematical vocabulary and 8 headline theorem statements in `Challenge.lean` (582 lines, 29,263 bytes; well within the 1,000-line / 100 KiB limit; Mathlib-only imports; `sorry` confined strictly to the 8 theorem bodies; zero `String`/`Char` primitives). Mirror the definitions in `SyntacticGroupPreimageRanks/Defs.lean` so `Solution.lean` proves all 8 targets without importing `Challenge.lean`, and enumerate all 8 targets in `comparator.json`.
4. Record v0.4 project metadata (`formalization.yaml`) with human attribution `egilburg`, statement correspondence (`verification/CLAIM_MAP.md`), root `LICENSE.txt` (CC BY 4.0), and `THIRD_PARTY_NOTICES.txt`.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#reproducing-verification)

## Build, audit, and Comparator receipt

Verified locally on 26 December 2026 under Lean `v4.37.1` / Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`:

- **Clean full build (`rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build`)**: PASS (3,127 jobs; 0 errors, **0 warnings** outside `Challenge.lean`; only the 8 deliberate `sorry` warnings on the theorem stubs in `Challenge.lean`).
- **Clean `Challenge.lean` build (`LAKE_ARTIFACT_CACHE=false lake build Challenge`)**: PASS (3,093 jobs; 582 lines, 29,263 bytes; only the 8 deliberate `sorry` warnings).
- **Axiom audit (`lake env lean -DwarningAsError=true Audit.lean`)**: PASS (0 errors, 0 warnings; all 33 audited declarations — 25 internal library theorems + all 8 `SyntacticGroupPreimageRanksPalomar.*` Comparator endpoints — depend strictly on `{propext, Classical.choice, Quot.sound}`).
- **Independent 6-kernel Comparator (`LAKE_ARTIFACT_CACHE=false lake comparator --paranoid`)**: PASS across all 6 kernels (`Your solution is okay!`):
  - `Lean paranoid`: accepted
  - `lean4lean`: accepted (11,729 declarations checked)
  - `nanoda`: accepted
  - `con-leche`: accepted (11,732 declarations, `--verified`, 4.053s wall, 0.15 GiB peak RSS)
  - `con-ron`: accepted (11,732 declarations, `--verified`)
  - `Lean default`: accepted
- **Upstream `PalomarSubmission` validators**: PASS (`source_requirements.inspect_lean_sources`: 10 files checked, `module_required: True`, `maximum_lines: 10000`, 0 violations; `submission_contract.load_formalization_metadata` & `normalized_provenance`: valid v0.4 metadata, `result_origin: original`, `repository_role: substantive-development`).
- **Integrity and hygiene checks**: `sha256sum -c verification/PROOF_SHA256SUMS` all OK; 0 forbidden code tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`) outside `Challenge.lean`; 0 `String`/`Char.ofNat` code tokens in `Challenge.lean`/`Solution.lean`; 0 private repository/path references inside the package.
- **Note on hosted CI**: Hosted GitHub Actions are disabled by repository configuration and therefore unrun; all verification checks above were executed locally to 100% completion.
