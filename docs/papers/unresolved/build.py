"""Build the preprint with ReportLab, with no network or system font dependency."""
from pathlib import Path
import re, csv, sys, math, json, html
import os
os.environ["SOURCE_DATE_EPOCH"]="1797422400"  # Noon UTC on the preprint date.
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_JUSTIFY, TA_LEFT

HERE=Path(__file__).resolve().parent
TITLE='What Can a Dark Market Leave Undecided?'
SUB='Private policies, deferred allocation, and the cost of observation'
AUTHOR='Ember Arlynx'
VERSION='0.1.0'
DATE='16 December 2026'
FONTFILES=dict(Text='STIXGeneral.ttf',Bold='STIXGeneralBol.ttf',Italic='STIXGeneralItalic.ttf',
               BI='STIXGeneralBolIta.ttf',Sans='DejaVuSans.ttf',Strong='DejaVuSans-Bold.ttf')
def fonts():
    import os
    if os.environ.get("PAPER_FONTS"):return Path(os.environ["PAPER_FONTS"])
    root=HERE/'fonts'
    if not root.exists():
        import matplotlib
        root=Path(matplotlib.get_data_path())/'fonts/ttf'
    return root

W,H=612,792
M=46
R=W-M
FULL=R-M
GAP=20
COL=(FULL-GAP)/2
INK='#152633'; TEXT='#16232B'; MID='#395165'; TEAL='#006865'
FADE='#D2DEDF'; FILL='#EDF4F3'; RUST='#AD4323'; SLATE='#5A7486'
def color(c):return colors.HexColor(c)
def width(s,font='Text',size=10):return fm.stringWidth(s,font,size)

def line(x,y,u,v,clr=FADE,lw=.6):
    c.setStrokeColor(color(clr));c.setLineWidth(lw);c.line(x,y,u,v)
def rect(x,y,w,h,clr):
    c.setFillColor(color(clr));c.rect(x,y,w,h,fill=1,stroke=0)
def dot(x,y,r,clr=TEAL):
    c.setFillColor(color(clr));c.circle(x,y,r,fill=1,stroke=0)
def label(x,y,s,f='Sans',z=8,col=INK,pos='l'):
    c.setFillColor(color(col));c.setFont(f,z)
    {'l':c.drawString,'r':c.drawRightString,'c':c.drawCentredString}[pos](x,y,str(s))
def sty(z,lead,font='Text',align=TA_JUSTIFY,clr=TEXT):
    return ParagraphStyle('ps',fontName=font,fontSize=z,leading=lead,textColor=color(clr),
        splitLongWords=False,spaceBefore=0,spaceAfter=0,alignment=align,
        allowWidows=0,allowOrphans=0,justifyBreaks=0,spaceShrinkage=0.03)
def para(x,top,w,s,z=10.4,lead=12.4,font='Text',clr=TEXT):
    p=Paragraph(s,sty(z,lead,font,TA_LEFT,clr));h=p.wrap(w,1000)[1]
    p.drawOn(c,x,top-h)
    return top-h
def part(key):
    return (HERE/'parts'/(key+'.md')).read_text().strip()
SUBS=str.maketrans('₀₁₂₃₄ᵢ','01234i')
def scripts(s):
    s=re.sub('[₀₁₂₃₄ᵢ]+',lambda m:'<sub>'+m[0].translate(SUBS)+'</sub>',s)
    return s.replace('¹⁸','<super>18</super>').replace('2ⁿ','2<super>n</super>')
def inline(s):
    v=re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',html.escape(s,quote=False))
    return scripts(re.sub(r'\[(\d+)\]',r'<link href="#ref\1" color="#006865">[\1]</link>',v))
def bodyflows(src,z,lead,space):
    items=[]
    for p in re.split(r'\n\s*\n',src.strip()):
        tag='h' if p.startswith('## ') else ('m' if p.startswith('= ') else 'p')
        if tag=='h':
            obj=p[3:];h=lead+2
            if width(obj,'Bold',z*1.14)>COL:raise ValueError(obj)
        elif tag=='m':obj=p[2:];h=lead+.6
        else:
            obj=Paragraph(inline(p),sty(z,lead))
            h=obj.wrap(COL,2000)[1]
            if any(l[0]<-1 if isinstance(l,tuple) else l.extraSpace < -1 for l in obj.blPara.lines):
                print('check width',p[:53])
        items.append((tag,h,obj,space if tag!='h' else space+2))
    return items
def height(seq):
    return sum(h+sp for _,h,_,sp in seq)-(seq[0][3] if seq else 0)
def valid(items):
    return items and items[-1][0]=='p' and items[0][0]!='m'
def balance(items):
    choices=[]
    for j,(mode,h,p,sp) in enumerate(items):
        a,b=items[:j],items[j:]
        if valid(a) and valid(b):choices.append((a,b,0))
        if mode!='p' or (j and items[j-1][0]=='m'):continue
        for i in range(2,len(p.blPara.lines)-1):
            pieces=p.split(COL,i*p.style.leading+.01)
            if len(pieces)!=2:continue
            u,v=pieces
            ua=a+[('p',u.wrap(COL,2000)[1],u,sp)]
            vb=[('p',v.wrap(COL,2000)[1],v,0)]+b[1:]
            if valid(ua) and valid(vb):choices.append((ua,vb,2))
    return min(choices,key=lambda x:max(height(x[0]),height(x[1]))+x[2])
def rendercol(x,top,items,z,lead):
    y=top
    for i,(k,h,v,s) in enumerate(items):
        if i:y-=s
        if k=='p':v.drawOn(c,x,y-h)
        elif k=='h': label(x,y-z,v,'Bold',z*1.14,TEAL)
        else:
            q=min(z*1.03,(COL-3)*10/width(v))
            if q<8:print('small equation',v,q)
            s=sty(q,lead,'Text',1,INK)
            e=Paragraph(scripts(html.escape(v)),s)
            if e.wrap(COL,200)[1]>lead+.1:raise ValueError(v)
            e.drawOn(c,x,y-lead)
        y-=h
    return y
def columns(src,top,bottom,prefer=10.7):
    limit=top-bottom
    for i in range(29):
        z=prefer-i*.075
        lead=1.187*z;space=.47*z
        items=bodyflows(src,z,lead,space)
        a,b,penalty=balance(items)
        used=max(height(a),height(b))
        if used<=limit+.01: break
    if used>limit+.01:raise ValueError((src[:25],limit,used))
    for j in range(1,13):
        step=j*.009
        extra=bodyflows(src,z,lead*(1+step),space*(1+2*step))
        x,y,_=balance(extra)
        if max(height(x),height(y))>limit:break
        a,b=x,y
    base=[rendercol(left,top,chunk,z,lead) for left,chunk in [(M,a),(R-COL,b)]]
    assert min(base)>=bottom-.1 and z>=9.25,(base,z)
    print('page',c.getPageNumber(),'size',round(z,2),'ends',*[round(k) for k in base],'limit',bottom)
def frame(i,tag,title):
    c.bookmarkPage('page'+str(i));c.addOutlineEntry(title,'page'+str(i))
    label(M,758,'DREGG     /     WINTER WORKSHOP','Strong',7.5,TEAL)
    label(R,758,tag.upper(),'Sans',7.5,MID,'r')
    line(M,749,R,749,TEAL,.85)
    line(M,44,R,44)
    label(M,29,AUTHOR+'     /     '+DATE+'     /     Preprint '+VERSION,'Sans',7.35,MID)
    label(R,29,str(i).zfill(2)+'     /     12','Strong',7.4,TEAL,'r')
    if i>1:
        label(M,717,str(i).zfill(2),'Strong',13.3,TEAL)
        assert width(title,'Bold',20.5)<FULL-30,title
        label(M+29,715.5,title,'Bold',20.5,INK)
def caption(y,num,txt):
    return para(M,y,FULL,'<font name="Strong" size="7.4" color="#006865">'+num+'</font>   '+txt,9.2,11.2,'Text',MID)
def arrow(x,y,u,v,clr=TEAL):
    line(x,y,u,v,clr,1.15)
    a=math.atan2(v-y,u-x)
    for s in [-.5,.5]:line(u,v,u-5*math.cos(a+s),v-5*math.sin(a+s),clr,1.15)

def table(y,headers,records,align,bar=15):
    rect(M,y-bar,FULL,bar,FILL)
    for i,row in enumerate([headers]+records):
        for (pos,side),t in zip(align,row):
            label(M+pos,y-bar*(i+1)+4.3,t,('Strong' if not i else 'Sans'),7.7 if not i else 8.1,
                  TEAL if not i else TEXT,side)
        line(M,y-bar*(i+1),R,y-bar*(i+1))
    return y-bar*(len(records)+1)

def timeline(y):
    rect(M,y-89,FULL,89,FILL)
    coords=[M+12,M+139,M+271,M+402]
    for i,(x,title,header,r1,r2) in enumerate(zip(coords,
        ['Award','Split','Dispatch','Discharge'],['10:00','10:01','10:30','12:00'],
        ['Buyer pays 40 Y.','Worker gets 3 X.','Seller supplies 6 X.','Two claims pay'],
        ['Vault backs 10 X.','Buyer keeps 7 X.','Vault still owes 10 X.','7 X and 3 X.'])):
        label(x,y-15,header,'Strong',8,TEAL)
        if i<3:arrow(x+7,y-27,coords[i+1]-9,y-27)
        dot(x+2,y-27,3.15,TEAL)
        label(x,y-46,title,'Bold',12.6)
        label(x,y-61,r1,'Sans',8.05,MID)
        label(x,y-74,r2,'Sans',8.05,MID)
    return caption(y-97,'FIG. 1','A proposed service. Dispatch can replace backing after the split. If the seller never arrives, the original 10 X must still be available. The time labels illustrate one history.')-12

def groups(y):
    vals=[('A   No arrival before sale one',[(2,1),(6,4),(4,3)],'0'),
          ('B   One arrival before sale one',[(3,2),(4,2),(4,3)],'1/36')]
    for i,(tag,pairs,pr) in enumerate(vals):
        x=M+i*(COL+GAP)
        label(x,y-10,tag,'Strong',8.2,TEAL)
        line(x,y-16,x+COL,y-16)
        for j,(a,b) in enumerate(pairs):
            x0=x+2+j*65
            label(x0,y-30,'Sale '+str(j+1),'Sans',7.2,MID)
            for k in range(a):
                dot(x0+3+k*8,y-41,2.8,TEAL if k<b else RUST)
            label(x0,y-58,f'{b} of {a}','Bold',10,INK)
        label(x+COL-4,y-30,'Both live','Sans',7.1,MID,'r')
        label(x+COL-3,y-52,pr,'Bold',15,RUST,'r')
        line(x,y-66,x+COL,y-66)
    return caption(y-74,'FIG. 2','Dots show population counts after arrivals. Green dots survive a sale and orange dots leave. The two original lots have the same individual survival probability in both histories. Their joint survival probabilities differ.')-10

def portfolio(y):
    for j,lst in enumerate([[(0,1),(0,2),(1,2)],[(0,1),(0,2),(0,3)]]):
        x=M+j*(COL+GAP)
        pts=[(x+42,y-8),(x+5,y-72),(x+79,y-72),(x+42,y-50)]
        for sel in (False,True):
            for b in range(4):
                for a in range(b):
                    if ((a,b) in lst)==sel:
                        line(*pts[a],*pts[b],TEAL if sel else '#91A7AE',2.9 if sel else .9)
        for u,v in pts:dot(u,v,3.25,INK)
        label(x+99,y-19,['Triangle','Star'][j],'Strong',9,TEAL)
        label(x+99,y-36,'Expected payout     3/2','Sans',8.5,MID)
        label(x+99,y-52,'Guaranteed payout   '+str(j),'Bold',11.7)
        label(x+99,y-68,['Complement connected','Complement isolates a vertex'][j],'Sans',7.35,MID)
    return caption(y-86,'FIG. 3','A uniform spanning tree awards three tickets. The thick edges belong to the holder. Deleting them leaves one connected component on the left and two on the right.')-11

def path(y):
    for j in (0,1):
        x=M+j*(COL+GAP)
        label(x,y-10,['Three offers','Add the missing offer'][j],'Strong',8.2,TEAL)
        points=[(x+13+48*i,y-38) for i in range(4)]
        line(*points[0],*points[3],SLATE,1.5)
        if j:
            c.setStrokeColor(color(RUST));c.setLineWidth(1.3)
            c.bezier(x+13,y-38,x+13,y-2,x+157,y-2,x+157,y-38)
        for i,(u,v) in enumerate(points):
            dot(u,v,9,TEAL if i%2==0 else INK)
            label(u,v-2.7,'ABCD'[i],'Strong',7.8,'#FFFFFF','c')
        label(x+COL,y-32,'Advance','Sans',7.4,MID,'r')
        label(x+COL,y-48,['1/2','1'][j],'Bold',14,RUST,'r')
        line(x,y-58,x+COL,y-58)
    return caption(y-65,'FIG. 4','The holder accepts A or D. Under a common colour coin, preview gives success with certainty in both graphs. Adding AD brings advance choice to the same value.')-9

def scale(y):
    with (HERE/'artifacts/measurements.csv').open() as inp:
        data={(r['case'],r['metric']):float(r['value'])/1e6 for r in csv.DictReader(inp) if r['experiment']=='allocation'}
    metrics=['eager_online','eager_admitted','deferred_online']
    names=['Eager, full capacity','Eager, admitted slots','Deferred, flat','Deferred, mixed','Deferred, rising']
    rows=[('flat',metrics[0]),('flat',metrics[1]),('flat',metrics[2]),('mixed',metrics[2]),('ramp',metrics[2])]
    t=y-7
    for i,((case,key),name) in enumerate(zip(rows,names)):
        v=data[case,key];x=M+122;w=v*4.02
        yy=t-16*i
        label(M,yy-3,name,'Sans',7.9,MID)
        rect(x,yy-4.5,w,9,([SLATE,INK]+[TEAL]*3)[i])
        if i>=2:rect(x,yy-4.5,4.02*data[case,'deferred_closes'],9,RUST)
        label(x+w+6,yy-3,'%.2f MB'%v,'Strong',7.6,TEAL if i>1 else INK)
    return caption(y-87,'FIG. 5','Online traffic summed over 32 simulated closes, including terminal allocation. Each orange sliver marks 0.94 MB spent before exit. Only the cost at exit varies across these three deferred histories.')-10

def fig(i,y):
    if i==2:return timeline(y)
    if i==4:return groups(y)
    if i==5:return portfolio(y)
    if i==7:
        bot=table(y,['Alice’s policy','Alice pays','Bob pays','Goal met'],
            [['First only','1','0','Yes'],['Both conditional on Bob','2','1','Yes']],
            [(6,'l'),(300,'r'),(398,'r'),(508,'r')])
        return caption(bot-6,'TABLE 1','The only successful plans in the shared-bit example. Alice’s first payment occurs in both. Bob can identify her policy from his own participation.')-11
    if i==8:return path(y)
    if i==9:return scale(y)
    if i==10:
        bot=table(y,['Experiment','Proof, bytes','Compute + prove','Verifier path'],
            [['Permit, fixed priority','338,637','17.81 s','3.30 s'],['Permit, classifier','339,287','18.87 s','3.31 s'],
            ['Wallet redemption, run 1','337,703','17.25 s','1.74 s'],['Wallet redemption, run 2','336,387','20.19 s','2.08 s']],
            [(6,'l'),(251,'r'),(385,'r'),(510,'r')])
        return caption(bot-7,'TABLE 2','Single host, 64 independent slots. Permit timers include proof decoding and two verifications. Wallet timers include one proof decode and verification during posting. Compilation, funding and later wallet checks are separate.')-13
    if i==11:
        bot=table(y,['Route search','Coarse dots','Exact dots','Joins','Median'],
            [['Full precision','0','564','1,560','9.90 ms'],['Refine both routes','564','46','3,996','14.92 ms'],['Refine entering edges','564','37','6,268','19.95 ms']],
            [(6,'l'),(213,'r'),(315,'r'),(394,'r'),(510,'r')])
        return caption(bot-7,'TABLE 3','Five-run local medians on one synthetic route search. Refinement saves exact arithmetic but repeats the optimization. Joins count the candidate pairs considered.')-14
    return y

PAGES=[
('intro','Introduction','Distributed systems    /    Research preprint'),
('model','The observer is part of the specification','Model and methods'),
('dispatch','When a fill discloses a seller','Privacy and dispatch'),
('ladder','A reversible book and a failed summary','Deferred allocation'),
('portfolios','Guaranteed proceeds before a draw','Joint lotteries'),
('composition','What survives composition?','Economic relations'),
('permission','One settlement for every private policy','Private permissions'),
('branch','The right to preview alternatives','Choice and disclosure'),
('scaling','Which costs scale with the book?','Evaluation'),
('proof','From a private rule to a redeemable claim','Collaborative proofs'),
('discussion','Where the savings move','Discussion and related work'),
('refs','References and reproducibility','Research record')]
def references(y):
    refs=list(csv.reader((HERE/'references.tsv').read_text().splitlines(),delimiter='\t'))
    positions=[]
    for j in range(2):
        x=(M,R-COL)[j]; yy=y
        for k,(a,t,issue,href) in enumerate(refs[j*7:j*7+7],start=1+7*j):
            c.bookmarkHorizontalAbsolute('ref'+str(k),yy)
            label(x,yy-8,f'[{k}]','Strong',7.8,TEAL)
            s=html.escape(a)+' <link color="#006865" href="'+html.escape(href)+'">'+html.escape(t)+'</link> '+html.escape(issue)
            yy=para(x+22,yy,COL-22,s,9.9,11.9)-9
        positions.append(yy)
    yy=min(positions)-4;line(M,yy,R,yy,TEAL)
    label(M,yy-24,'Artifact guide','Bold',15)
    tab=table(yy-36,['Reproduction target','Included material','Required environment'],[
        ['Model claims','17 modules and theorem inventory','Lean 4.37.0-rc2'],
        ['Finite controls','Reference outputs and exact counts','Python 3.10 or newer'],
        ['Fractional colouring','Three numerical programs','SciPy and Python'],
        ['Allocation traffic','Both eager baselines and deferred','NumPy and cryptography'],
        ['Wallet settlement','Patch and two run records','Workshop checkout and Rust']],
        [(5,'l'),(162,'l'),(377,'l')],16)
    y=para(M,tab-13,FULL,'The companion archive contains the paper source, a 17-entry research trail and a map from the reported measurements to the underlying artifacts. The million-ticket run is included as recorded data. The archive does not reproduce host timings, deploy a venue or include private inputs. The proof experiment requires a separate checkout. See the reproduction guide for the exact revision and commands.',10.2,12.5)
    y=para(M,y-9,FULL,'<b>Reading the evidence.</b> The research trail identifies revisions, alternative designs and failed inferences. Its final comparison separates the right to evaluate alternative histories from the ability to obtain the inputs needed to do so. Source references in the archive use paths relative to the workshop tree.',10.2,12.5)
    y=para(M,y-10,FULL,'<b>Authorship and disclosure.</b> Ember Arlynx directed the investigation. OpenAI Codex and collaborating AI agents assisted with derivations, code, experiments, analysis and drafting. Suggestions from other language models informed the hypotheses. This working paper has not undergone external peer review or a production security audit.',10.2,12.5)
    print('references end',y)
    assert y>=52

def intro():
    label(M,705,TITLE,'Bold',25.2)
    assert width(TITLE,'Bold',25.2)<FULL
    label(M,680,SUB,'Text',15.8,TEAL)
    label(M,650,AUTHOR,'Strong',10.1)
    label(R,650,DATE+'     /     v'+VERSION,'Sans',8.3,MID,'r')
    line(M,635,R,635,FADE,.7)
    y=para(M,621,FULL,'<font name="Strong" color="#006865" size="8.0">ABSTRACT</font>    '+inline(part('abstract')),11.15,13.45)
    line(M,y-12,R,y-12,FADE)
    label(M,y-40,'01','Strong',11,TEAL)
    label(M+23,y-41,'Introduction','Bold',17)
    columns(part('intro'),y-56,65,10.8)

def build(name):
    global c
    for k,path in FONTFILES.items():fm.registerFont(TTFont(k,str(fonts()/path)))
    fm.registerFontFamily('Text',normal='Text',bold='Bold',italic='Italic',boldItalic='BI')
    for path in (HERE/'parts').glob('*.md'):
        chars=set(scripts(path.read_text()))-set(chr(i) for i in range(128))
        missing=[k for k in chars if not fm.getFont('Text').face.charToGlyph.get(ord(k))]
        if missing:raise ValueError((path,missing))
    c=canvas.Canvas(str(name),pagesize=(W,H),invariant=1,pageCompression=1)
    c.setTitle(TITLE+' '+SUB); c.setAuthor(AUTHOR);c.setKeywords('dark coordination, private markets, allocation, Lean, verification');c.setSubject('Research preprint on the design of private coordination rules')
    c.setCreator('Dregg Winter Workshop / ReportLab')
    for i,(key,title,tag) in enumerate(PAGES,1):
        frame(i,tag,title)
        if i==1:intro()
        elif i==12:references(694)
        else:
            top=fig(i,692)
            columns(part(key),top,60)
        c.showPage()
    c.save()

if __name__=='__main__':
    build(sys.argv[1] if len(sys.argv)>1 else HERE/'dark-coordination.pdf')
