"""Redraw the paper's two vector figures from the released data."""
import csv, os
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

def fontdir():
    root = Path(__file__).resolve().parent / 'fonts'
    if root.is_dir():
        return root
    if os.environ.get('PAPER_FONTS'):
        return Path(os.environ['PAPER_FONTS'])
    import matplotlib
    return Path(matplotlib.get_data_path()) / 'fonts' / 'ttf'

for face in ('DejaVuSans','DejaVuSans-Bold'):
    pdfmetrics.registerFont(TTFont(face,str(fontdir()/(face+'.ttf'))))

from reportlab.lib.colors import HexColor as color

ink = color('#152531')
light = color('#929EA1')
highlight = color('#00635D')
rust = color('#A44322')
width = 242

def start(path,title,height):
    page = Canvas(str(path),pagesize=(width,height),invariant=True,pageCompression=1,initialFontName="DejaVuSans")
    page.setTitle(title)
    page.setAuthor("Ember Arlynx")
    return page

def portfolios(out):
    c=start(out/'portfolios.pdf','Identical expectations and different guarantees',99)
    for j,own in enumerate([[(0,1),(0,2),(1,2)],[(0,1),(0,2),(0,3)]]):
        mid=61+120*j
        vertices=[(mid,93),(mid-37,29),(mid+37,29),(mid,51)]
        for selected in [False,True]:
            c.setStrokeColor(highlight if selected else light)
            c.setLineWidth(2.6 if selected else 0.9)
            for i in range(4):
                for k in range(i):
                    if ((k,i) in own)==selected:
                        c.line(*vertices[k],*vertices[i])
        c.setFillColor(ink)
        for x,y in vertices:
            c.circle(x,y,3.0,stroke=0,fill=1)
        c.setFont('DejaVuSans-Bold',8.5)
        c.drawCentredString(mid,13,['Triangle','Star'][j])
        c.setFont('DejaVuSans',8)
        c.drawCentredString(mid,3,'Guaranteed payout  '+str(j))
    c.showPage()
    c.save()

def traffic(out):
    path=Path(__file__).parent/'artifacts/measurements.csv'
    data={(r['case'],r['metric']):int(r['value'])/1e6 for r in csv.DictReader(path.open())
        if r['experiment']=='allocation' and r['unit']=='bytes'}
    c=start(out/'traffic.pdf','Communication across 32 calls and final exit',123)
    c.setFillColor(ink)
    c.setFont('DejaVuSans-Bold',8.1)
    c.drawString(0,112,'Online traffic (MB)')
    x0=77
    c.setLineWidth(.35)
    for x in range(0,81,20):
        x1=x0+1.59*x
        c.setStrokeColor(color('#CAD3D4')); c.line(x1,13,x1,103)
        c.setFillColor(ink); c.setFont('DejaVuSans',7)
        c.drawCentredString(x1,3,str(x))
    rows=[('Padded eager','flat','eager_online'),('Admitted eager','flat','eager_admitted'),
          ('Deferred, flat','flat','deferred_online'),('Deferred, mixed','mixed','deferred_online'),
          ('Deferred, rising','ramp','deferred_online')]
    for i,(name,case,key) in enumerate(rows):
        y=96-i*17-(6 if i>1 else 0)
        c.setFont('DejaVuSans',7.55);c.setFillColor(ink)
        c.drawString(0,y-3,name)
        length=data[case,key]*1.59
        c.setFillColor([light,ink,highlight,highlight,highlight][i])
        c.rect(x0,y-4.5,length,9,stroke=0,fill=1)
        if i>1:
            c.setFillColor(rust)
            c.rect(x0,y-4.5,1.59*data[case,'deferred_closes'],9,stroke=0,fill=1)
        c.setFont('DejaVuSans-Bold',7.45);c.setFillColor(ink)
        c.drawString(x0+length+4,y-2.9,'%.2f'%data[case,key])
    for x,label,col in [(133,'Closes',rust),(187,'Exit',highlight)]:
        c.setFont('DejaVuSans',7.3);c.setFillColor(col);c.rect(x,112,6,6,stroke=0,fill=1)
        c.setFillColor(ink);c.drawString(x+9,112,label)
    c.showPage()
    c.save()

if __name__ == '__main__':
    import sys
    out = Path(sys.argv[1]) if len(sys.argv) == 2 else Path.cwd()
    portfolios(out)
    traffic(out)
