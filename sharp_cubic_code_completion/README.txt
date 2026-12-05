Sharp order bounds and a complexity transition for finite maximal code completion
Revision r4 · 5 December 2026
Source: github.com/egilburg/aimath
Edition archive: https://github.com/egilburg/aimath/tree/sharp_cubic_code_completion-r4/sharp_cubic_code_completion

Over an arbitrary finite alphabet with a distinguished letter, the report
decides finite maximal code completion with at most three other letters
per output word. It proves the sharp pure-order bound 2H, characterizes
the singleton exceptions, and gives their exact minimum cap four.
With spelled inputs and alphabet, cap-two decision and reconstruction are
polynomial-time and cap-three decision is NP-complete. The hardness already
holds for binary uniquely decipherable inputs having two or three markers
per word.

Read sharp_cubic_code_completion.pdf or rebuild it with sh build_report.sh.
The report includes the written proofs. The standalone Lean supplement
verifies the numbered results. The Python control replays remain included.
See verification/CLAIM_MAP.txt and verification/BUILD_AND_AUDITS.txt.

No human expert review is recorded. See LICENSE.txt and THIRD_PARTY_NOTICES.txt.
