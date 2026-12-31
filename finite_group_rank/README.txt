Perrin’s rank conjecture for bifix codes
A counterexample and uniform lower bounds
Revision r1 · 31 December 2026
https://github.com/egilburg/aimath/tree/finite_group_rank-r1/finite_group_rank

Read finite_group_rank_conjecture.pdf (6 pages). The editable source is finite_group_rank_conjecture.tex and includes the references.

For a nonempty finite bifix code with n words and a transitive full maximal subgroup of degree d ≥ 1 in the syntactic monoid of its star, let k be that group’s minimum number of generators. The known bound n ≥ d + 1 for k = 2 strengthens to n ≥ d + 2 for k ≥ 3. Ten binary words suffice at (d,k) = (8,3), contradicting the proposed seventeen. Equality in the new bounds at unbounded degrees for each fixed k ≥ 2 determines the best rank-only additive term. Exact minima at prescribed pairs remain open in general.

Verification

Compared the 2012 conjecture with the distinct 2003 question. Checked the minimal decoder and the lifting and branching arguments. Reconstructed the ten-word example and its group of order 32, checked all 496 unordered pairs and found a generating triple. Reviewed the finite-field parameter choices, translation argument and generator counts for the unbounded families. The submitter reported that Gemini Neon verified the mathematics. The review date, exact inputs, procedure and transcript were not supplied. AI review of a written proof. Finite computations check examples only. No formal proof, independent human review or priority assessment. See verification/CLAIM_MAP.txt for the proof by section and verification/PROVENANCE.json for the review record.

Rebuild

Use pdfTeX 1.40.26, TeX Live 2025/dev (Debian), Latexmk 4.86, Python 3.12.14 and ReportLab 4.4.9 for the diagram. From a clean copy of this directory run

    sh build_report.sh 1798675200 finite_group_rank_conjecture.tex

Compare build/finite_group_rank_conjecture.pdf with the supplied PDF. The expected digest and source list are in verification/source_closure.json. Different TeX or font installations can affect the PDF bytes.

Cite the report by title, revision and edition URL. See citation.bib. This AI-generated mathematical report is shared under CC BY 4.0 (LICENSE.txt). External tools and referenced works retain their own licenses.

Run sha256sum -c SHA256SUMS to check the archive files. See CORRECTIONS.txt or https://github.com/egilburg/aimath/issues for corrections.
