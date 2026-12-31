Perrin’s rank conjecture for bifix codes
A counterexample and uniform lower bounds
Revision r4 · 31 December 2026
https://github.com/egilburg/aimath/tree/finite_group_rank-r4/finite_group_rank

Read finite_group_rank_conjecture.pdf (6 pages). The editable source is finite_group_rank_conjecture.tex and includes the references.

For a nonempty finite bifix code with n words and a transitive full maximal subgroup of degree d ≥ 1 in the syntactic monoid of its star, let k be that group’s minimum number of generators. The known bound n ≥ d + 1 for k = 2 strengthens to n ≥ d + 2 for k ≥ 3. Ten binary words suffice at (d,k) = (8,3), contradicting the proposed seventeen. Equality in the new bounds at unbounded degrees for each fixed k ≥ 2 determines the best rank-only additive term. Exact minima at prescribed pairs remain open in general.

Lean proof notice

Lean 4.37.1 checked eight theorems. They cover the uniform lower bounds, the ten-word binary counterexample, the equality families and the optimal coefficients. Rank means the minimum number of generators of the full group on the idempotent image. The additional folding hypothesis used in the comparison with free preimage rank is unnecessary for the uniform bounds.

Standalone proof and reproduction instructions
https://github.com/egilburg/aimath/tree/be7717d9288f0820a999f2b4562a4383a3a073a2/finite_group_rank
Correspondence to the eight theorems
https://github.com/egilburg/aimath/blob/be7717d9288f0820a999f2b4562a4383a3a073a2/finite_group_rank/verification/CLAIM_MAP.md

Verification

The clean statement build, full project build, transitive axiom audit of 34 declarations and six-kernel comparison of the eight statements passed on 31 December 2026. This edition retains the verified inputs. See verification/CLAIM_MAP.txt for the proof by section and verification/PROVENANCE.json for the review record.

Compared the 2012 conjecture with the distinct 2003 question. Checked the minimal decoder and the lifting and branching arguments. Reconstructed the ten-word example and its group of order 32, checked all 496 unordered pairs and found a generating triple. Reviewed the finite-field parameter choices, translation argument and generator counts for the unbounded families. The submitter reported that Gemini Neon verified the mathematics. The review date, exact inputs, procedure and transcript were not supplied.

The formalization covers the mapped statements under their encoded assumptions. The sharp bounds concern each rank across degrees. The minimum at an arbitrary prescribed pair of degree and rank remains open in general. Finite computations check examples only. No human expert review or priority assessment is recorded.

Revision r4 restores the two-paragraph disclosure by removing the extra verification sentence from §1. The title block links to the proof and claim map. The mathematics, proof inputs and earlier Lean verification are unchanged.

Rebuild

Use pdfTeX 1.40.26, TeX Live 2025/dev (Debian), Latexmk 4.86, Python 3.12.14 and ReportLab 4.4.9 for the diagram. From a clean copy of this directory run

    sh build_report.sh 1798675200 finite_group_rank_conjecture.tex

Compare build/finite_group_rank_conjecture.pdf with the supplied PDF. The expected digest and source list are in verification/source_closure.json. Different TeX or font installations can affect the PDF bytes.

Cite the report by title, revision and edition URL. See citation.bib. This AI-generated mathematical report is shared under CC BY 4.0 (LICENSE.txt). External tools and referenced works retain their own licenses.

Run sha256sum -c SHA256SUMS to check the archive files. See CORRECTIONS.txt or https://github.com/egilburg/aimath/issues for corrections.

Third-party notices

The reader supplies the build tools. TeX Live distributes packages under their individual licenses. See the TeX Live distribution’s LICENSE.TL and the corresponding texmf-dist/doc entries, including pdfTeX (GPL), LaTeX (LPPL), Latin Modern (GUST Font License), AMSFonts (SIL Open Font License for current releases) and the URW base fonts (see the URW notices for Nimbus Sans). Latexmk is GPL version 2 or later. Debian packages include their notices under /usr/share/doc in each package’s copyright file. Referenced works retain their own licenses.

The diagram is built locally using Python (Python Software Foundation License, see the Python distribution’s LICENSE) and ReportLab (see the installed distribution’s licenses/LICENSE). ReportLab supplies the Bitstream Vera fonts used in the diagram. The following font notice is from reportlab/fonts/bitstream-vera-license.txt.

Bitstream Vera Fonts Copyright

The fonts have a generous copyright, allowing derivative works (as
long as "Bitstream" or "Vera" are not in the names), and full
redistribution (so long as they are not *sold* by themselves). They
can be be bundled, redistributed and sold with any software.

The fonts are distributed under the following copyright:

Copyright
=========

Copyright (c) 2003 by Bitstream, Inc. All Rights Reserved. Bitstream
Vera is a trademark of Bitstream, Inc.

Permission is hereby granted, free of charge, to any person obtaining
a copy of the fonts accompanying this license ("Fonts") and associated
documentation files (the "Font Software"), to reproduce and distribute
the Font Software, including without limitation the rights to use,
copy, merge, publish, distribute, and/or sell copies of the Font
Software, and to permit persons to whom the Font Software is furnished
to do so, subject to the following conditions:

The above copyright and trademark notices and this permission notice
shall be included in all copies of one or more of the Font Software
typefaces.

The Font Software may be modified, altered, or added to, and in
particular the designs of glyphs or characters in the Fonts may be
modified and additional glyphs or characters may be added to the
Fonts, only if the fonts are renamed to names not containing either
the words "Bitstream" or the word "Vera".

This License becomes null and void to the extent applicable to Fonts
or Font Software that has been modified and is distributed under the
"Bitstream Vera" names.

The Font Software may be sold as part of a larger software package but
no copy of one or more of the Font Software typefaces may be sold by
itself.

THE FONT SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO ANY WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT
OF COPYRIGHT, PATENT, TRADEMARK, OR OTHER RIGHT. IN NO EVENT SHALL
BITSTREAM OR THE GNOME FOUNDATION BE LIABLE FOR ANY CLAIM, DAMAGES OR
OTHER LIABILITY, INCLUDING ANY GENERAL, SPECIAL, INDIRECT, INCIDENTAL,
OR CONSEQUENTIAL DAMAGES, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF THE USE OR INABILITY TO USE THE FONT
SOFTWARE OR FROM OTHER DEALINGS IN THE FONT SOFTWARE.

Except as contained in this notice, the names of Gnome, the Gnome
Foundation, and Bitstream Inc., shall not be used in advertising or
otherwise to promote the sale, use or other dealings in this Font
Software without prior written authorization from the Gnome Foundation
or Bitstream Inc., respectively. For further information, contact:
fonts at gnome dot org.

Copyright FAQ
=============

   1. I don't understand the resale restriction... What gives?

      Bitstream is giving away these fonts, but wishes to ensure its
      competitors can't just drop the fonts as is into a font sale system
      and sell them as is. It seems fair that if Bitstream can't make money
      from the Bitstream Vera fonts, their competitors should not be able to
      do so either. You can sell the fonts as part of any software package,
      however.

   2. I want to package these fonts separately for distribution and
      sale as part of a larger software package or system.  Can I do so?

      Yes. A RPM or Debian package is a "larger software package" to begin
      with, and you aren't selling them independently by themselves.
      See 1. above.

   3. Are derivative works allowed?
      Yes!

   4. Can I change or add to the font(s)?
      Yes, but you must change the name(s) of the font(s).

   5. Under what terms are derivative works allowed?

      You must change the name(s) of the fonts. This is to ensure the
      quality of the fonts, both to protect Bitstream and Gnome. We want to
      ensure that if an application has opened a font specifically of these
      names, it gets what it expects (though of course, using fontconfig,
      substitutions could still could have occurred during font
      opening). You must include the Bitstream copyright. Additional
      copyrights can be added, as per copyright law. Happy Font Hacking!

   6. If I have improvements for Bitstream Vera, is it possible they might get
       adopted in future versions?

      Yes. The contract between the Gnome Foundation and Bitstream has
      provisions for working with Bitstream to ensure quality additions to
      the Bitstream Vera font family. Please contact us if you have such
      additions. Note, that in general, we will want such additions for the
      entire family, not just a single font, and that you'll have to keep
      both Gnome and Jim Lyles, Vera's designer, happy! To make sense to add
      glyphs to the font, they must be stylistically in keeping with Vera's
      design. Vera cannot become a "ransom note" font. Jim Lyles will be
      providing a document describing the design elements used in Vera, as a
      guide and aid for people interested in contributing to Vera.

   7. I want to sell a software package that uses these fonts: Can I do so?

      Sure. Bundle the fonts with your software and sell your software
      with the fonts. That is the intent of the copyright.

   8. If applications have built the names "Bitstream Vera" into them,
      can I override this somehow to use fonts of my choosing?

      This depends on exact details of the software. Most open source
      systems and software (e.g., Gnome, KDE, etc.) are now converting to
      use fontconfig (see www.fontconfig.org) to handle font configuration,
      selection and substitution; it has provisions for overriding font
      names and subsituting alternatives. An example is provided by the
      supplied local.conf file, which chooses the family Bitstream Vera for
      "sans", "serif" and "monospace".  Other software (e.g., the XFree86
      core server) has other mechanisms for font substitution.
