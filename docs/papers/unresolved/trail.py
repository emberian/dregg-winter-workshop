"""Render the independent research companion, with links to pinned revisions."""
import html,re,sys
from reportlab.pdfgen import canvas
from build import (HERE, W, H, M, R, FULL, TITLE, AUTHOR, VERSION, DATE, INK, TEAL,
                   MID, RUST, FADE, FILL, inline, label, line, para, rect, width, fonts,
                   FONTFILES, fm, TTFont, Paragraph, sty, TA_LEFT)
import build

BOOK='What Can a Dark Market Leave Undecided?'
ROOT='https://github.com/emberian/dregg-winter-workshop/blob/'
def pins(spec):
    parts=re.findall(r"`([^`]+)`",spec)
    ids=[s for s in parts if '/' not in s]
    files=[s for s in parts if '/' in s]
    for n,f in enumerate(files):
        rev=ids[min(n,len(ids)-1)]
        yield (rev,f)

def locators(y,src,x,draw):
    here=x
    for rev,path in pins(src):
        if here==x:
            if draw:label(here,y-1,rev,'Strong',7.7,MID)
            here+=62
        nm=path.split('/')[-1]
        wd=width(nm,'Sans',7.9)
        if here+wd>R:
            y-=13;here=x+62
        if draw:
            label(here,y-1,nm,'Sans',7.9,TEAL)
            build.c.linkURL(ROOT+rev+'/'+path,(here,y-4,here+wd,y+8),relative=0,thickness=0)
        here+=wd+15
    return y-15

def page(grp,top,z,gap,draw=False):
    y=top
    for entry in grp:
        title, rest=entry.split('\n',1)
        num,title=title.split('. ',1)
        blocks=rest.strip().split('\n\n')
        if draw:
            line(M,y,R,y,FADE,.8)
            label(M,y-21,num.zfill(2),'Strong',10.5,TEAL)
            label(M+37,y-22,title,'Bold',15.3)
        y-=31
        for block in blocks[:-1]:
            p=Paragraph(inline(block),sty(z,z*1.22,'Text',TA_LEFT))
            ph=p.wrap(FULL-37,1000)[1]
            y-=ph
            if draw:p.drawOn(build.c,M+37,y)
            y-=6
        y=locators(y-5,blocks[-1],M+37,draw)
        y-=gap
    return y+gap

def render(path):
    for k,f in FONTFILES.items():fm.registerFont(TTFont(k,str(fonts()/f)))
    fm.registerFontFamily('Text',normal='Text',bold='Bold',italic='Italic',boldItalic='BI')
    build.c=c=canvas.Canvas(str(path),pagesize=(W,H),invariant=1,pageCompression=1)
    c.setTitle(TITLE+' Research trail');c.setAuthor(AUTHOR)
    c.setSubject('Supplementary research trajectory and evidence locators')
    c.setCreator('Dregg Winter Workshop / ReportLab')
    txt=(HERE/'trajectory.md').read_text().strip()
    meta,*entries=txt.split('\n## ')
    intro=meta.split('\n\n')[1:]
    titles=['The service we wanted','What could wait?','Which history counts?',
            'When scale changed the question','How much freedom survived?',
            'Which alternatives exist?']
    assert len(entries)==17
    for j,title in enumerate(titles):
        grp=entries[j*3:j*3+3]
        c.bookmarkPage('p'+str(j));c.addOutlineEntry(title,'p'+str(j))
        label(M,758,'DREGG     /     RESEARCH TRAIL','Strong',7.5,TEAL)
        label(R,758,'SUPPLEMENT     /     '+str(j+1)+' OF 6','Sans',7.5,MID,'r')
        line(M,749,R,749,TEAL,.85)
        label(M,710,title,'Bold',24,INK)
        label(M,689,AUTHOR+'     /     '+BOOK,'Sans',9,MID)
        line(M,44,R,44)
        label(M,29,AUTHOR+'     /     '+DATE+'     /     v'+VERSION,'Sans',7.35,MID)
        label(R,29,'S'+str(j+1),'Strong',8,TEAL,'r')
        y=669
        if not j:
            for para0 in intro:y=para(M,y,FULL,inline(para0),10.3,12.1)-7
            y-=4
        for t in range(50):
            z=11.85-t*.065
            end=page(grp,y,z,8)
            if end>=61:break
        gap=min(30,8+(end-61)/max(len(grp)-1,1))
        end=page(grp,y,z,gap,True)
        print(j+1,z,end)
        assert end>=59 and z>=9.35
        if j==5:
            y=end-20
            line(M,y,R,y,TEAL,.85)
            label(M,y-23,'Why we stopped here','Bold',15.3,TEAL)
            y=para(M,y-34,FULL,'The last two tests ask different questions. One grants a caller every hypothetical reply, then measures the power of choosing among them. The other asks how another party can keep a contribution indispensable. A local simulator cannot decide, on its own, whether a distant institution will honor its transcript. That boundary is part of the specification of the market.',10.8,13.3)
            assert y>49,y
        c.showPage()
    c.save()
if __name__=='__main__':render(sys.argv[1] if len(sys.argv)>1 else HERE/'research-trail.pdf')
