Sharp order bounds and a complexity transition for finite maximal code completion
Revision r5 · 26 December 2026
Source: github.com/egilburg/aimath
Edition archive: https://github.com/egilburg/aimath/tree/sharp_cubic_code_completion-r5/sharp_cubic_code_completion
Standalone Lean 4.37.1 proof: https://github.com/egilburg/aimath/tree/6618fcad867854266aa48a7623b17df68ffc05c0/sharp_cubic_code_completion

Over an arbitrary finite alphabet with a distinguished letter, the report
decides finite maximal code completion with at most three other letters
per output word. It proves the sharp pure-order bound 2H, characterizes
the singleton exceptions, and gives their exact minimum cap four.
With spelled inputs and alphabet, cap-two decision and reconstruction are
polynomial-time and cap-three decision is NP-complete. The hardness already
holds for binary uniquely decipherable inputs having two or three markers
per word.

The written arguments carry over from public r4. Read
sharp_cubic_code_completion.pdf or rebuild it deterministically with
./build_report.sh. The accompanying standalone Lean 4.37.1 project
(pinned at commit 6618fcad867854266aa48a7623b17df68ffc05c0) verifies the
numbered results across six independent Comparator kernels. The Python
control replays remain included. See verification/CLAIM_MAP.txt,
verification/BUILD_AND_AUDITS.txt, and verification/PROVENANCE.json.

No human expert review is recorded. See LICENSE.txt and THIRD_PARTY_NOTICES.txt.
