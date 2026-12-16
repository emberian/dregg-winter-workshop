"""Generate the vector diagrams for the accompanying Typst source."""
from pathlib import Path
from reportlab.graphics.shapes import Drawing, Rect, Line, String, Polygon, Circle
from reportlab.graphics import renderSVG
from reportlab.lib.colors import HexColor as color
from reportlab import rl_config
rl_config.invariant = 1
root = Path(__file__).resolve().parent
ink = color("#142e41")
blue = color("#166753")
orange = color("#b44725")
gray = color("#48606d")
rule = color("#aac0c3")

def label(x,y,s,size=10,c=ink,bold=False,anchor='middle'):
    return String(x,y,s,fontName='Helvetica-Bold' if bold else 'Helvetica',fontSize=size,
                  textAnchor=anchor,fillColor=c)

def line(x,y,u,v,c=rule,lw=1):
    return Line(x,y,u,v,strokeColor=c,strokeWidth=lw)

def matrix():
    d=Drawing(462,112)
    colors = [color(v) for v in ['#e9eeee','#d5e5e6','#bbd6d7','#91bfc3','#76adb3','#5797a0']]
    for i in range(3):
        for j in range(4):
            x,y=3+36*j,75-26*i
            d.add(Rect(x,y,34,24,fillColor=colors[i+j],strokeColor=None))
            d.add(label(x+17,y+8,'abcdef'[i+j],12,ink,True))
    d.add(label(74,6,'Six independent field elements',9,gray))
    d.add(line(166,16,166,103))
    for i,txt in enumerate(['b u + c v + d w','c u + d v + e w','d u + e v + f w']):
        y=84-i*26
        d.add(label(184,y,txt,11,ink,True,'start'))
        d.add(line(275,y+3,299,y+3,gray))
        d.add(Polygon([299,y+3,294,y,294,y+6],fillColor=gray,strokeColor=None))
        d.add(label(310,y,['3. Solve for b','2. Solve for c','1. Solve for d'][i],10,blue,True,'start'))
    d.add(label(182,6,'Fix a, e, f and the output. Read from the bottom up.',9,gray,False,'start'))
    return d

def costs():
    d=Drawing(462,128)
    for j,(name,top,high) in enumerate([('Field products',124,1500000),('XORs',124,9000000)]):
        x=[101,284][j]
        d.add(label(x,top-6,name,10,ink,True,'start'))
        for i,(a,b) in enumerate([((1459920,3091214),(783872,1471431)),((487256,8978307),(480229,3986233))]):
            for t,(pair,c) in enumerate([(a,blue),(b,orange)]):
                y=96-51*i-17*t
                val=pair[j]
                d.add(Rect(x,y,111*val/high,9,strokeColor=None,fillColor=c))
                d.add(label(x+118,y+1,f'{val:,}',9,ink,False,'start'))
                if j==0:
                    d.add(label(0,y+1,['Recursive','CRT'][i] if not t else '',9,ink,True,'start'))
                    d.add(label(51,y+1,['Direct','Helper'][t],9,c,False,'start'))
    d.add(line(0,65,460,65,lw=.5))
    d.add(label(0,5,'22 tables, 616 columns. CRT strip widths are 219 for the first matrix and 56 for the second.',9,gray,False,'start'))
    return d

for name, obj in [('hankel',matrix()),('costs',costs())]:
    dest=root/(name+'.svg')
    renderSVG.drawToFile(obj,str(dest))
    text=dest.read_text().replace('Helvetica-Bold','Libertinus Serif').replace('Helvetica','Libertinus Serif')
    dest.write_text(text)
