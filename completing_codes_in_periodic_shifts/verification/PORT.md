# r3 port and verification

## Source and proof scope

The source is the standalone Lean 4.33.1 supplement in public r3 at commit
`564ffc01f230a1d7b1abb1d1d96a8881b184f707`. The source already includes the
complete unconditional proof closure for all formalized claims of the r3
report: Theorem 1 (existential completion, explicit unbordered least-period
power witness, and finiteness preservation), Example 2, Section 3 overlap
rigidity and Lemma 3, the Section 3 bordered counterexample, the Section 5
phase-graph acyclicity and length bounds (`h(p + 1) - 2` and
`(h + 1)p + h - 2`), and Corollary 4 for finite unions of `r` periodic orbits.
The port preserves the entire proof development.
[Source supplement](https://github.com/egilburg/aimath/tree/564ffc01f230a1d7b1abb1d1d96a8881b184f707/completing_codes_in_periodic_shifts/lean)

## Port steps

1. Pin Lean `v4.37.1` and the matching Mathlib commit
   `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Commit the resolved dependency
   manifest in `lake-manifest.json`. The project uses the same library trust
   boundary as the original r3 supplement.
2. Convert all Lean source files to the Lean 4 module system (`module`,
   `public import`, `@[expose] public section`). Every tracked `.lean` file is
   well below the 10,000-line limit (largest module:
   `PeriodicShiftCodes/Overlap.lean` at 827 lines), so no source splitting was
   required.
3. Apply the minimal Lean 4.37 / Mathlib `58f6e1a` updates:
   - Update `Nat.strong_induction_on` alternative label `| h` to `| ind` in
     `PeriodicShiftCodes/Overlap.lean`.
   - Replace deprecated `Set.nonempty_iff_ne_empty.mpr` with
     `Set.ne_empty_iff_nonempty.mp` in `PeriodicShiftCodes/Completion.lean` so
     the library builds with zero warnings.
   - Move `def NonemptyWords` above `variable {A : Type*}` in
     `PeriodicShiftCodes/Defs.lean` so its universe parameter (`u_1`) matches
     `Challenge.lean` verbatim.
4. Put the mathematical vocabulary and all 10 headline statements of the r3
   report in `Challenge.lean` (250 lines, 11,850 bytes, Mathlib-only imports,
   deliberate theorem `sorry`s only). Put the matching proved declarations in
   `Solution.lean` (transporting the two concrete binary examples from
   `PeriodicShiftCodes.AB` to `Fin 2` via `abEquivFin2`) and enumerate all 10
   endpoints in `comparator.json`.
5. Record the v0.4 project metadata (`formalization.yaml`), source links,
   licence (`LICENSE.txt`), and third-party notices (`THIRD_PARTY_NOTICES.txt`).
   Export the tracked project files to `completing_codes_in_periodic_shifts/`
   on the shared [public Lean branch](https://github.com/egilburg/aimath/tree/lean)
   under an authorized release.

[Claim correspondence](CLAIM_MAP.md) · [Build commands](../README.md#build-and-verify)

## Build and audit receipt

The full package built from a clean `.lake/build` directory on 2026-12-25 with
Lean `v4.37.1` (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and
Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` using:

- `LAKE_ARTIFACT_CACHE=false lake build Challenge` (independent statement check;
  exit 0, 2,031 jobs, with only the 10 intentional theorem `sorry`s),
- `LAKE_ARTIFACT_CACHE=false lake build` (exit 0, 2,053 jobs, 0 errors and
  0 warnings outside `Challenge.lean`),
- `lake env lean -DwarningAsError=true Audit.lean` (exit 0), and
- `lake comparator --paranoid` (sandboxed with `bubblewrap`, exit 0; all 6
  kernels accepted the solution: Lean paranoid, `lean4lean` (7,827
  declarations), `nanoda`, `con-leche` (7,830 declarations), `con-ron` (7,830
  declarations), and Lean default).

The audit checked 45 declarations and reported 45 transitive axiom checks
(all 35 original r3 audit checks plus all 10 `PeriodicShiftCodesPalomar`
Comparator endpoints). The only axioms reported were `Classical.choice`,
`Quot.sound`, and `propext`. All 10 intentional proof holes are confined to
`Challenge.lean`. An independent read-back review verified statement fidelity,
completeness, and metadata compliance against the r3 report. The proof sources
and pins verified by this run are recorded in [PROOF_SHA256SUMS](PROOF_SHA256SUMS).
