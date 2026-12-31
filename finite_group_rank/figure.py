"""Draw the graph of the second omitted mark, contracting the A-cycles."""
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

fonts = Path(reportlab.__file__).parent / "fonts"
for face in ("Vera", "VeraBd"):
    pdfmetrics.registerFont(TTFont(face, str(fonts / (face + ".ttf"))))

Path("build").mkdir(exist_ok=True)
c = Canvas("build/omissions.pdf", pagesize=(464, 81), invariant=1,
           initialFontName="Vera")
c.setTitle("The omission graph in degree eight")
c.setAuthor("")
ink = HexColor("#142f43")
teal = HexColor("#00665b")


def label(x, y, text, size=9, color=ink, face="Vera"):
    c.setFont(face, size)
    c.setFillColor(color)
    c.drawCentredString(x, y, text)


c.setLineWidth(1.15)
c.setStrokeColor(teal)
c.line(113, 31, 191, 31)
c.line(280, 31, 355, 31)
label(152, 38, "2 to 8", color=teal)
label(317, 38, "9 to 1", color=teal)
c.bezier(280, 19, 303, 1, 333, 1, 355, 19)
label(317, 12, "4 to 6")
c.bezier(212, 45, 171, 80, 299, 80, 259, 45)
c.bezier(377, 45, 336, 80, 464, 80, 424, 45)
label(235, 58, "5 to 5")
label(400, 58, "3 to 7")
for center, cycle in [(68, "8"), (235, "5   9   2   4"), (400, "1   3   7   6")]:
    c.setFillColor(HexColor("#e4f3f0"))
    c.roundRect(center - 45, 17, 90, 28, 6, stroke=1, fill=1)
    label(center, 27, cycle, 10, ink, "VeraBd")
c.showPage()
c.save()
