# Finite noncompletion of Shor's code and sharp triangle violations for complete bayonet codes

Standalone Lean `v4.37.1` formalization (Palomar Comparator layout, `module` system)
for *Finite noncompletion of Shor's code and sharp triangle violations for complete
bayonet codes* (public revision `r5`, formalizing the `r4` theorem statements).

## Contents

- `Challenge.lean` — Mathlib-only, tactic-free statement module (no `String`/`Char.ofNat`
  primitives) declaring all 21 target theorems across all 8 numbered results,
  `cordero_multiplier_closure`, binary cap-4 exclusion, and supporting factorization
  theorems.
- `Solution.lean` — Unconditional (`sorry`-free) proofs bridging `ShorAndStrongTrianglePalomar`
  to `ShorAndStrongTriangle` and `ReutenauerFactorization`.
- `Audit.lean` — Audits all 58 declarations (21 Comparator endpoints + 34 original `r4`
  `Audit.lean` declarations + 3 original `r4` `FactorizationAudit.lean` declarations)
  under `-DwarningAsError=true`.
- `comparator.json` — Standard Palomar Comparator configuration (`permitted_axioms`:
  `propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — Palomar metadata (`v0.4`).
- `BinaryNonfreeFactorization/`, `BoundedCodeFactors/`, `ReutenauerFactorization/` —
  Reused Lean `v4.37.1` foundations (from `sharp_cubic_code_completion` on `aimath:lean`).
- `ShorAndStrongTriangle/` — Complete formalization including all 102 kernel-checked
  certificate shards (`DualBelow72`, `DualEarly72`, `DualExcess72`, `OrderGraphsCerts`).
- `verification/` — `CLAIM_MAP.md`, `PORT.md`, and `PROOF_SHA256SUMS`.

## Toolchain & Verification

- Toolchain: `leanprover/lean4:v4.37.1`
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- The audit found one axiom-free declaration and 57 using exactly `{propext, Classical.choice, Quot.sound}`
- Reproduction on Linux with Lean, Python 3 and bubblewrap installed

```bash
set -e
LAKE_ARTIFACT_CACHE=false lake build Challenge
rm -rf .lake/build && LAKE_ARTIFACT_CACHE=false lake build
lake env lean -DwarningAsError=true Audit.lean
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$(lean --print-prefix)/bin/con-ron" <<'PY'
import json, sys
with open("comparator.json") as f:
    config = json.load(f)
config["external_kernels"] = {"con-ron": [sys.argv[2]]}
with open(sys.argv[1], "w") as f:
    json.dump(config, f)
PY
LAKE_ARTIFACT_CACHE=false lake comparator --config "$cfg"
```

- **Kernel replay note:** Local end-to-end verification replays the full exported
  proof under both `Lean default` and `con-ron` (Palomar's
  mandatory independent second kernel). A representative 6-kernel
  `lake comparator --paranoid` spike covering the 4 heaviest shards (one from each
  shard family: `DualBelow72/Shard26`, `DualEarly72/Shard16`, `DualExcess72/Shard07`,
  `OrderGraphsCerts/Shard27`) was also verified (`Your solution is okay!`, 774 s across
  `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and `Lean default`).
  Full end-to-end 6-kernel `--paranoid` replay across all 102 shards was not run on
  the 7.8 GiB local verification host because it extrapolates to ~3.2–5.2+ hours with
  monotonic RSS growth in `nanoda`.

## License & Review

Licensed under CC BY 4.0 (`LICENSE.txt`, `THIRD_PARTY_NOTICES.txt`).
No independent human expert review is recorded.
