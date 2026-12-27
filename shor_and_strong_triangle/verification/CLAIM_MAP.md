# Lean Claim Map

*Finite noncompletion of Shor's code and sharp triangle violations for complete bayonet codes*
Public revision `r5` (Lean `v4.37.1` standalone Palomar package formalizing `r4` theorems).

All 21 Comparator endpoints are declared in `Challenge.lean` (Mathlib-only,
tactic-free definitions, zero `String`/`Char.ofNat` primitives) and proved
unconditionally in `Solution.lean`. `Audit.lean` checks all 58 declarations
(21 Comparator endpoints + 34 original `r4` `Audit.lean` declarations + 3
original `r4` `FactorizationAudit.lean` declarations).

## Numbered Results & Comparator Endpoints

| Manuscript Result | Comparator Endpoint (`ShorAndStrongTrianglePalomar.*`) | Library Origin |
|---|---|---|
| Lemma 1 | `lemma_1_necessary` | `ShorAndStrongTriangle.lemma_1_necessary` (`BayonetCBC.lean`) |
| Lemma 2 | `lemma_2_common_border` | `ShorAndStrongTriangle.lemma_2_common_border` (`CommonBorder.lean`) |
| Cordero [Cor24, Thm 7.2] | `cordero_multiplier_closure` | `ShorAndStrongTriangle.cordero_multiplier_closure` (`CommonBorder.lean`) |
| Lemma 3 | `lemma_3_parity` | `ShorAndStrongTriangle.lemma_3_parity` (`ParityCore.lean`) |
| Theorem 4 (CBC) | `theorem_4_no_cbc_completion` | `ShorAndStrongTriangle.theorem_4_no_cbc_completion` (`ParityObstruction.lean`) |
| Theorem 4 (finite maximal) | `theorem_4_no_finite_maximal_completion` | `ShorAndStrongTriangle.theorem_4_no_finite_maximal_completion` (`ParityObstruction.lean`) |
| Corollary 5 (5-word family) | `corollary_5_shor_family` | `ShorAndStrongTriangle.corollary_5_shor_family` (`ParityObstruction.lean`) |
| Corollary 5 (Shor's 16-word code) | `shor16_no_finite_maximal_completion` | `ShorAndStrongTriangle.shor16_no_finite_maximal_completion` (`ParityObstruction.lean`) |
| Corollary 5 (66 catalogue codes) | `all_66_catalogue_codes_uncompletable` | `ShorAndStrongTriangle.all_66_catalogue_codes_uncompletable` (`ParityObstruction.lean`) |
| Theorem 6 (bundled) | `theorem_6_triangle` | `ShorAndStrongTriangle.theorem_6_triangle` (`TriangleMain.lean`) |
| Theorem 6 (`n ≤ 71`, literal) | `theorem_6_below_72_shortLiteral` | `ShorAndStrongTriangle.theorem_6_below_72_shortLiteral` (`TriangleMain.lean`) |
| Theorem 6 (`n = 72, k = 31` witness) | `theorem_6_early_72_witness` | `ShorAndStrongTriangle.theorem_6_early_72_witness` (`TriangleMain.lean`) |
| Theorem 6 (`n = 72` sharp excess +2) | `theorem_6_excess_72_sharp` | `ShorAndStrongTriangle.theorem_6_excess_72_sharp` (`TriangleMain.lean`) |
| Theorem 6 (finite maximal order ≥ 72) | `theorem_6_finite_maximal_order_ge_72` | `ShorAndStrongTriangle.theorem_6_finite_maximal_order_ge_72` (`TriangleMain.lean`) |
| Theorem 7 (`X1..X4` exact order 144) | `theorem_7_144` | `ShorAndStrongTriangle.theorem_7_144` (`Order144Lower.lean`) |
| Theorem 7 (finite maximal order ≥ 144) | `theorem_7_max_code_order_ge_144` | `ShorAndStrongTriangle.theorem_7_max_code_order_ge_144` (`Order144Lower.lean`) |
| Theorem 7 (binary `X2` order ≥ 144) | `X2_max_code_order_ge_144` | `ShorAndStrongTriangle.X2_max_code_order_ge_144` (`Order144Lower.lean`) |
| Theorem 8 (binary `AB` cap-4) | `theorem_8_cap4` | `ShorAndStrongTriangle.theorem_8_cap4` (`Cap4Main.lean`) |
| Theorem 8 (relabelling-invariant cap-4) | `theorem_8_cap4_binary` | `ShorAndStrongTriangle.theorem_8_cap4_binary` (`Cap4Main.lean`) |
| Supporting factorization | `reutenauer_factorization` | `ReutenauerFactorization.reutenauer_factorization` (`MainTheorem.lean`) |
| Supporting pure power | `exists_unique_pure_power` | `ReutenauerFactorization.exists_unique_pure_power` (`Corollaries.lean`) |

## Additional Audited Library Declarations (`Audit.lean` Parts B & C)

The following 16 supporting declarations supplement the library results in the table. All declarations from the original `r4` `Audit.lean` and
`FactorizationAudit.lean` are also type-checked and axiom-audited:

- `corollary_5_shor_family_no_cbc`, `shor16_no_cbc_completion`, `all_66_catalogue_codes_no_cbc`
- `theorem_6_below_72`, `theorem_6_early_72`, `theorem_6_excess_72`, `theorem_6_scaling`
- `theorem_7_upper`, `theorem_7_lower`
- `shorFive_isCode`, `shor16_isCode`, `catalogue66_length`
- `Order72.complete_bayonet_code`, `ShorAndStrongTriangle.Witness31.complete_bayonet_code`, `Order144.complete_bayonet_code`
- `ReutenauerFactorization.reutenauer_factorization_fps`

## Scope Notes

- Corollary 5 uses the separate `shorFive_isCode` check for unique
  decipherability. Its noncompletion statement alone would not imply that
  the input is a code. The audit also includes `shor16_isCode`.
- The cutoff counts in the bundled Theorem 6 count bayonet cells. The
  separate literal-dictionary bound below order 72 assumes `k < n`, so
  the unary word is excluded. The sharp excess upper bound is in
  `theorem_6_triangle`.
- The lower bounds on pure order in a finite maximal code leave existence
  of such completions open. For `X2` the exclusion applies to binary codes
  with at most four occurrences of the marker per word.

- The order-72 and order-144 attainments are complete bayonet tables (`IsCBC`).
  The cap-4 exclusion (`Theorem 8`) concerns actual binary finite maximal codes.
- `catalogue66Cells` in `Challenge.lean` drops the `String` labels (`"Y1"`..`"P3"`)
  from `ShorAndStrongTriangle.catalogue66` so `Challenge.lean` contains zero
  `String`/`Char.ofNat` primitives. `Solution.lean` proves
  `catalogue66Cells = ShorAndStrongTriangle.catalogue66.map (fun e => e.2.1)` by `rfl`.
