Generating bifix codes in recurrent languages
A constructive answer to Perrin’s question on internal transformations
Revision r3 · 31 December 2026
https://github.com/egilburg/aimath/tree/bifix_transformations-r3/bifix_transformations

Read bifix_transformations.pdf (5 pages). The editable source is bifix_transformations.tex and includes the references.

Every finite F-maximal bifix code T of degree d over a nonempty recurrent factorial language F on a finite alphabet can be generated from the length-d layer of F by modified internal transformations. The intermediate codes are finite and F-maximal of degree d, with words drawn from factors of T. The construction takes polynomial time given T under this promise. The report bounds every such sequence and characterizes which individual moves preserve finiteness, maximality and degree together. A uniformly recurrent example drops from degree three to two.

Lean proof notice

Lean 4.37.1 checked eight theorems, including generation, the quadratic move bound, the single-move criterion and the strict degree drop. The instrumented algorithm returns the same pivots as the target-only algorithm. Its abstract cost is at most 128(n + 1)⁹ for total input length n. The counter can omit work such as recomputing list lengths at each offset.

Standalone proof and reproduction instructions
https://github.com/egilburg/aimath/tree/78f9b4a49c4f4d38a14ee25b5b2ba854102fcfc0/bifix_transformations
Correspondence to the eight theorems
https://github.com/egilburg/aimath/blob/78f9b4a49c4f4d38a14ee25b5b2ba854102fcfc0/bifix_transformations/verification/CLAIM_MAP.md

Verification

Two clean builds of the Lean project, a transitive axiom audit of 48 declarations and a six-kernel comparison of the eight statements passed on 31 December 2026. The written argument was reviewed separately by AI. See verification/CLAIM_MAP.txt and verification/PROVENANCE.json for coverage, earlier reviews and limitations.

The formal cost bound applies to the defined counter. Polynomial running time follows separately from the written scan argument. The formalization covers the mapped statements under their encoded assumptions. Finite tests check examples only. No human expert review or priority assessment is recorded.

This edition adds the Lean proof and its claim map. It makes explicit the finite-code hypothesis for coverage, the use of finite maximality when testing degree alone, and the restriction to nonempty factors in the count. The generation theorem and the counterexamples are unchanged.

Rebuild

Use pdfTeX 1.40.26, TeX Live 2025/dev (Debian), Latexmk 4.86. From a clean copy of this directory run

    sh build_report.sh 1798675200 bifix_transformations.tex

Compare build/bifix_transformations.pdf with the supplied PDF. The expected digest and source list are in verification/source_closure.json. Different TeX or font installations can affect the PDF bytes.

Cite the report by title, revision and edition URL. See citation.bib. This AI-generated mathematical report is shared under CC BY 4.0 (LICENSE.txt). External tools and referenced works retain their own licenses.

Run sha256sum -c SHA256SUMS to check the archive files. See CORRECTIONS.txt or https://github.com/egilburg/aimath/issues for corrections.

Third-party notices

The reader supplies the build tools. TeX Live distributes packages under their individual licenses. See the TeX Live distribution’s LICENSE.TL and the corresponding texmf-dist/doc entries, including pdfTeX (GPL), LaTeX (LPPL), Latin Modern (GUST Font License), AMSFonts (SIL Open Font License for current releases) and the URW base fonts (see the URW notices for Nimbus Sans). Latexmk is GPL version 2 or later. Debian packages include their notices under /usr/share/doc in each package’s copyright file. Referenced works retain their own licenses.

Lean and its dependencies are installed separately. Their sources and license notices are listed with the proof.
https://github.com/egilburg/aimath/blob/78f9b4a49c4f4d38a14ee25b5b2ba854102fcfc0/bifix_transformations/THIRD_PARTY_NOTICES.txt
