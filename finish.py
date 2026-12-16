"""Add the header and page numbers to the research draft after pdflatex."""
import io
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter
from pathlib import Path
source=PdfReader("note.pdf")
assert len(source.pages)==6
out=PdfWriter()
out.clone_document_from_reader(source)
for number,page in enumerate(out.pages,start=1):
    w,h=map(float,(page.mediabox.width,page.mediabox.height))
    margin=23/25.4*72
    stream=io.BytesIO()
    canvas=Canvas(stream,pagesize=(w,h),invariant=True)
    canvas.setStrokeColor(HexColor('#B2CEC9'))
    canvas.setLineWidth(.65)
    for y in (h-46,47):
        canvas.line(margin,y,w-margin,y)
    canvas.setFont('Helvetica-Bold',8)
    canvas.setFillColor(HexColor('#006B60'))
    canvas.drawString(margin,h-37,'ARITHMETIC TENSOR GEOMETRY    /    RESEARCH NOTE')
    canvas.drawRightString(w-margin,h-37,'15 DEC 2026')
    canvas.setFillColor(HexColor('#3B536A'))
    canvas.drawString(margin,31,'PROOF DRAFT    /    INDEPENDENT REVIEW PENDING')
    canvas.drawRightString(w-margin,31,f'{number:02d}   /   {len(source.pages):02d}')
    canvas.showPage()
    canvas.save()
    stream.seek(0)
    page.merge_page(PdfReader(stream).pages[0])
with Path('ATG-stabilizer-rank.pdf').open('wb') as f:
    out.write(f)
