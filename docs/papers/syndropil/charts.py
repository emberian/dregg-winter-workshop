"""Native PDF figures for the two-column paper. No network access."""
import json
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

here=Path(__file__).resolve().parent
src=here.parents[2]/'docs/notes'
fig=here/'figures'
fig.mkdir(exist_ok=True)
dark='#142B3D';teal='#006E65';rust='#AC4220';gray='#465563';pale='#D9E1E3'
def load(n):return json.loads((src/n).read_text())
def make(name,h):
    global pdf
    pdf=Canvas(str(fig/(name+'.pdf')),invariant=True,pagesize=(244,h))
    pdf.setTitle(name)
def line(x,y,u,v,c=pale,s=.45):
    pdf.setStrokeColor(HexColor(c));pdf.setLineWidth(s);pdf.line(x,y,u,v)
def txt(x,y,v,size=7.2,f='Helvetica',c=dark,a='left'):
    pdf.setFillColor(HexColor(c));pdf.setFont(f,size)
    {'left':pdf.drawString,'right':pdf.drawRightString,'mid':pdf.drawCentredString}[a](x,y,str(v))
def box(x,y,w,h,c):
    pdf.setFillColor(HexColor(c));pdf.rect(x,y,w,h,fill=1,stroke=0)
def point(x,y,n,c):
    if n==0:box(x-1.65,y-1.65,3.3,3.3,c)
    elif n==1:
        pdf.setFillColor(HexColor(c));pdf.circle(x,y,1.8,stroke=0,fill=1)
    else:
        for i in (1,-1):line(x-1.9,y-1.9*i,x+1.9,y+1.9*i,c,1.15)
def graph(name,xx,xvalues,ticks,series,xlabel,ylabel,labels):
    make(name,145)
    txt(1,137,ylabel,7.8,'Helvetica-Bold')
    for k in ticks:
        yy=32+k/ticks[-1]*80
        line(20,yy,241,yy);txt(16,yy-2.5,k,a='right')
    for x,v in zip(xx,xvalues):txt(x,20,v,a='mid')
    txt(130,5,xlabel,7.8,'Helvetica-Bold',a='mid')
    for i,(vs,c,l) in enumerate(zip(series,[teal,rust,dark],labels)):
        old=None
        for x,v in zip(xx,vs,strict=True):
            y=32+80*v/ticks[-1]
            if old:line(*old,x,y,c,1.1)
            point(x,y,i,c);old=(x,y)
        z=[4,86,173][i]
        point(z,125,i,c);txt(z+5,122.5,l,7.3,c=c)
    pdf.save()
m=load('syndropil/directional.json')['results']
graph('bounds',[25+26.3*x['bits'] for x in m],[x['bits'] for x in m],[0,32,64,96,128],
      [[x[k] for x in m] for k in ['directional','rounding','energy']],
      'Fractional bits','Certified decisions out of 128',['Directional','Rounding-aware','Energy'])
graph('rank',[26,96,166,236],[1,4,16,64],[0,16,32,48,64],[[1,4,16,64],[1,4,16,48],[1]*4],
      'Positions checked (log scale)','Rank of the difference matrix over M31',['255 projections','First projection','One column'])
make('seam',98)
d=load('trajectory-seam.json')['per_layer']
for i,(field,s,c) in enumerate([('crossed_bad','A   Entire cache, failed local test',rust),('propagated','B   One layer, changed boundary',teal),('one_bad','C   One layer, failed local test',rust)]):
    top=91-26*i
    txt(1,top,s,7.4,'Helvetica-Bold')
    for j,n in enumerate(d[field]):box(1+j*3.8,top-13,3.15,9,c if n else pale)
for j in (0,15,31,37,47,63):
    txt(2.6+3.8*j,15,j,7,c=rust if j==37 else gray,a='mid')
txt(122,2,'Layer index',7.6,'Helvetica-Bold',a='mid')
pdf.save()
make('memory',91)
txt(1,83,'Live arithmetic arrays, decimal MB',8,'Helvetica-Bold')
for i,(stage,num) in enumerate([('Full epoch',6605.111296),('Nine rows',582.014976),('After prefill',339.501056),('Rows spent',145.489920)]):
    y=65-i*19
    txt(1,y,stage,7.8)
    box(51,y-1,154,7,pale)
    box(51,y-1,154*num/6700,7,rust if i==0 else teal)
    txt(243,y,f'{num:,.1f}',7.7,'Helvetica-Bold',a='right')
pdf.save()
