# Lean v4.37.1 Palomar Port Notes

## Toolchain Upgrade

- Source edition: `r4` (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, 143 `.lean` files, 0 files > 10,000 lines).
- Ported package: `leanprover/lean4:v4.37.1`, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, 144 `.lean` files (`module` header on every file, max 7,529 lines in `Cap4EliminationSmall.lean`).

## Reused Foundation Modules (16 files)

The companion Lean `v4.37.1` package `sharp_cubic_code_completion` supplies 16 modules. Fifteen are identical. Only the final 20 `#print axioms` commands were removed from `BayonetWitnesses.lean`.

- `BinaryNonfreeFactorization/{Binary,Defs}.lean` (replacing legacy `CodeFoundations/{BinaryAlphabet,Words}.lean`)
- `BoundedCodeFactors/{Converse,Mass,Series}.lean` (replacing legacy `CodeFoundations/{Converse,Mass,Series}.lean`)
- `ReutenauerFactorization/{Corollaries,FPS,FlowerAutomaton,GaussLemma,MainTheorem,MinimalIdeal,PolyDivision}.lean`
- `ShorAndStrongTriangle/{BayonetCBC,BayonetWitnesses,Cap4Foundations,CyclicTiling}.lean`

## Lean v4.37.1 Compatibility Changes

1. Added `module`, `public import`, and `@[expose] public section` headers to all 125 ported files (plus `Audit.lean`, `Challenge.lean`, `Solution.lean`).
2. Replaced the 5 `Array.range`/`Array.map` calls that fail to reduce under `decide +kernel` in Lean `v4.37.1` `module` mode (`DivisorGraphCore.lean` ×1, `OrderGraphsCerts/Types.lean` ×4) with `((List.range ...).map ...).toArray`, and updated `Array.getElem_map`/`Array.getElem_range` at `OrderGraphsCerts/Types.lean:423` to `List.getElem_toArray`/`List.getElem_map`/`List.getElem_range`.
3. Removed `private` from definitions referenced in public definitions/theorems under `module` mode (`checkCoversShortGo*`, `smoke*` in `ActiveRUPCheck.lean`; `smokeRefuteC6` in `DivisorGraphCore.lean`; `bgCap3`, `bg21`, `bg12` in `Cap4EliminationSmall.lean`; `rank5Base`, `W`, `wEnc` in `Cap4EliminationOrder3.lean`).
4. Updated deprecated Lean `v4.37.1` lemma names (`if_pos`→`ite_eq_left`, `if_neg`→`ite_eq_right`, `dif_pos`→`dite_eq_left`, `dif_neg`→`dite_eq_right`, `Finset.nonempty_iff_ne_empty`→`Finset.ne_empty_iff_nonempty`, `Finsupp.add_apply`→`add_apply`, `Finsupp.coe_finsetSum`→`FunLike.coe_sum`, `Complex.exp_nat_mul`→`Complex.exp_natCast_mul`, `zmodRingEquivOfEq`→`ZMod.ringEquivCongr`).
5. Fixed minor `v4.37.1` proof adjustments in `ParityCore.lean`, `Order72Scaling.lean`, `ActiveRUPCheck.lean`, and `Cap4EliminationOrder3.lean`, and stripped stray `#print axioms`/`#check` statements from library files (centralized in `Audit.lean`).

## Kernel Replay Verification & Honest Disclosure

- **End-to-end replay:** Verified across the full exported proof under both `Lean default` (`lake comparator`) and `con-ron` (Palomar's mandatory independent second kernel).
- **6-kernel `--paranoid` spike:** Prior to the full port, a representative 6-kernel `lake comparator --paranoid` spike ran over the 4 heaviest certificate shards (one from each shard family: `DualBelow72/Shard26`, `DualEarly72/Shard16`, `DualExcess72/Shard07`, `OrderGraphsCerts/Shard27`). All 6 kernels accepted (`Your solution is okay!`, 774 s total, `lean4lean` checked 7,430 declarations and `con-leche` and `con-ron` accepted 7,433 each; `Lean paranoid` 180 s / 4.07 GiB, `lean4lean` 192 s / 3.64 GiB, `nanoda` 110 s / 3.10 GiB monotonically rising, `con-leche` 68 s / 3.51 GiB, `con-ron` 59 s / 3.21 GiB, `Lean default` 130 s / 3.50 GiB).
- **Scope limitation:** Full end-to-end 6-kernel `--paranoid` replay across all 102 shards was not run on the 7.8 GiB local verification host because the spike extrapolates to ~3.2–5.2+ hours (weighted by shard bytes vs. shard count) with monotonic RSS growth in `nanoda` and 2-worker parallel peak risk in `con-leche`. Palomar's standard runner requires `Lean default` + `con-ron`.
- **Committed `comparator.json`:** Strictly Palomar-standard (`challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms` only; no `external_kernels` key).
