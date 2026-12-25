# r5 port and verification

## Source and proof scope

The source is the standalone Lean 4.33.1 supplement in public r5 at commit
`34afb790e98efaf41811554ebca237b507ed4836`. The source already includes the
complete unconditional proof closure for all formalized claims of the r5
report: the Section 2 stability criterion (eq. 1), Theorem 1 (same-arity binary
transfer with injective pullback morphism, freeness equivalence, and regularity
equivalence, including unary source alphabets), the Section 4 four-letter
ordered factorization (eq. 2) and explicit binary instance (regularity, outer
freeness, nonfree infinitely generated middle, and failure of every `C(p, q)`),
unary alphabet minimality, Theorem 2 (five-factor middle freeness iff `C(4, 4)`
iff some finite `C(p, q)`), slot-wise overlap pullback, and the direct overlap
counterexample. The port preserves the entire proof development.
[Source supplement](https://github.com/egilburg/aimath/tree/34afb790e98efaf41811554ebca237b507ed4836/binary_transfer_for_ordered_factorizations/lean)

## Port steps

1. Pin Lean `v4.37.1` and the matching Mathlib commit
   `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Commit the resolved dependency
   manifest in `lake-manifest.json`. The project uses the same library trust
   boundary as the original r5 supplement.
2. Convert all Lean source files to the Lean 4 module system (`module`,
   `public import`, `@[expose] public section`). Every tracked `.lean` file is
   well below the 10,000-line limit (largest module:
   `BinaryTransfer/Foundation/Binary.lean` at 1,153 lines), so no source
   splitting was required.
3. Apply the minimal Lean 4.37 / Mathlib `58f6e1a` updates:
   - Add explicit `public import Mathlib.Data.List.ReduceOption` and
     `public import Mathlib.Data.Fintype.Prod` to
     `BinaryTransfer/Foundation/Defs.lean` as required by Lean 4 module
     visibility.
   - Replace deprecated `push_neg`, `Set.mem_setOf_eq`, `if_pos`, and `if_neg`
     with `push Not`, `Set.mem_ofPred_eq`, `ite_eq_left`, and `ite_eq_right`,
     and clean up unused `simp` arguments and unused binder warnings so the
     entire library compiles with zero warnings.
   - Bind the `Fintype` instance anonymously in `AB.K3_isRegular`
     (`BinaryTransfer/Foundation/Binary.lean`) so `Fintype (σ × Fin 4)`
     synthesizes cleanly.
   - Replace the tactic proof term `by omega` inside `OverlapCond` with the
     explicit proof term `Nat.lt_succ_of_le (Nat.le_add_right p q)` so
     `Challenge.lean` and `Solution.lean` export matching proof-irrelevant
     constants without auxiliary `_proof_*` definitions.
4. Put the mathematical vocabulary and all 9 headline statements of the r5
   report in `Challenge.lean` (266 lines, 11,838 bytes, Mathlib-only imports,
   deliberate theorem `sorry`s only). Put the matching proved declarations in
   `Solution.lean` (transporting concrete binary and four-letter statements
   from `BinaryTransfer.Foundation.AB` and `BinaryTransfer.Foundation.Sigma4`
   to `Fin 2` and `Fin 4` via `abEquivFin2` and `sigma4EquivFin4`) and
   enumerate all 9 endpoints in `comparator.json`.
5. Record the v0.4 project metadata (`formalization.yaml`), source links,
   licence (`LICENSE.txt`), and third-party notices (`THIRD_PARTY_NOTICES.txt`).
   Export the tracked project files to
   `binary_transfer_for_ordered_factorizations/` on the shared
   [public Lean branch](https://github.com/egilburg/aimath/tree/lean) under an
   authorized release.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build and audit receipt

The full package built from a clean `.lake/build` directory on 2026-12-25 with
Lean `v4.37.1` (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and
Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` using:

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` (independent statement check;
  exit 0, 1,947 jobs, with only the 9 intentional theorem `sorry`s),
- `LAKE_ARTIFACT_CACHE=false lake build` (exit 0, 2,067 jobs, 0 errors and
  0 warnings outside `Challenge.lean`),
- `lake env lean -DwarningAsError=true Audit.lean` (exit 0), and
- `lake comparator --paranoid` (sandboxed with `bubblewrap`, exit 0; all 6
  kernels accepted the solution: Lean paranoid, `lean4lean` (7,184
  declarations), `nanoda`, `con-leche` (7,187 declarations), `con-ron` (7,187
  declarations), and Lean default).

The audit checked 72 declarations (`#check`) and reported 70 transitive axiom
checks (`#print axioms`), covering all 60 original r5 library checks plus
`orderedFactorization_nontrivial_eq_univ_of_subsingleton` and all 9
`BinaryTransferPalomar` Comparator endpoints. The only axioms reported were
`Classical.choice`, `Quot.sound`, and `propext` (`BinaryTransfer.isStable_pullback`
uses no axioms). All 9 intentional proof holes are confined to `Challenge.lean`.
An independent read-back review verified statement fidelity, completeness, and
metadata compliance against the r5 report. The proof sources and pins verified
by this run are recorded in [PROOF_SHA256SUMS](PROOF_SHA256SUMS).
