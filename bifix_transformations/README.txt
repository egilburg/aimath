Generating bifix codes in recurrent languages
A constructive answer to Perrin’s question on internal transformations
Revision r2 · 31 December 2026
https://github.com/egilburg/aimath/tree/bifix_transformations-r2/bifix_transformations

Read bifix_transformations.pdf (5 pages). The editable source is bifix_transformations.tex and includes the references.

Every finite F-maximal bifix code T of degree d over a nonempty recurrent factorial language F on a finite alphabet can be generated from the length-d layer of F by modified internal transformations. The intermediate codes are finite and F-maximal of degree d, with words drawn from factors of T. The construction takes polynomial time given T under this promise. The report bounds every such sequence and characterizes which individual moves preserve finiteness, maximality and degree together. A uniformly recurrent example drops from degree three to two.

Verification

Compared Perrin’s slides, the earlier transformation arguments and both versions of the finite index basis paper. Re-derived the inverse step including overlap, the parse identities, the termination bound and the degree-drop example. Finite tests cover 4,083 periodic orbit/code pairs for construction and 5,034 pivots for individual moves, including 942 degree drops. The submitter reported that Gemini Neon verified the mathematics. The review date, exact inputs, procedure and transcript were not supplied. AI review of a written proof. Finite computations check examples only. No formal proof, independent human review or priority assessment. See verification/CLAIM_MAP.txt for the proof by section and verification/PROVENANCE.json for the review record.

Rebuild

Use pdfTeX 1.40.26, TeX Live 2025/dev (Debian), Latexmk 4.86. From a clean copy of this directory run

    sh build_report.sh 1798675200 bifix_transformations.tex

Compare build/bifix_transformations.pdf with the supplied PDF. The expected digest and source list are in verification/source_closure.json. Different TeX or font installations can affect the PDF bytes.

Cite the report by title, revision and edition URL. See citation.bib. This AI-generated mathematical report is shared under CC BY 4.0 (LICENSE.txt). External tools and referenced works retain their own licenses.

Run sha256sum -c SHA256SUMS to check the archive files. See CORRECTIONS.txt or https://github.com/egilburg/aimath/issues for corrections.

Third-party notices

The reader supplies the build tools. TeX Live distributes packages under their individual licenses. See the TeX Live distribution’s LICENSE.TL and the corresponding texmf-dist/doc entries, including pdfTeX (GPL), LaTeX (LPPL), Latin Modern (GUST Font License), AMSFonts (SIL Open Font License for current releases) and the URW base fonts (see the URW notices for Nimbus Sans). Latexmk is GPL version 2 or later. Debian packages include their notices under /usr/share/doc in each package’s copyright file. Referenced works retain their own licenses.
