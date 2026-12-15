"""Static edition of the scenario catalog. Run with ReportLab installed."""
from pathlib import Path
from textwrap import dedent
from reportlab.lib import colors
from reportlab.lib.utils import simpleSplit
from reportlab.pdfbase import pdfmetrics as metrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

from cost_floors import catalog, CONCLUSIONS, LINKS, TITLES, usd

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'output/pdf/workshop-costs.pdf'
WIDTH, HEIGHT, PAD = 675, 880, 37
END = WIDTH-PAD
L = END-PAD
INK = '#122D3B'
LIGHT = '#E8F1F2'
WHITE = '#FFFFFF'
GREEN = '#00776D'
GOLD = '#A85223'
BLUE = '#345587'
QUIET = '#4C6372'
RULE = '#CEDBDE'
PAPER = '#F8F9F5'
FONT_DIR = Path('/System/Library/Fonts/Supplemental')
for name,system,fallback in [('R','Arial','Vera'),('B','Arial Bold','VeraBd'),
                             ('S','Georgia','Vera'),('SB','Georgia Bold','VeraBd')]:
    src = FONT_DIR/(system+'.ttf')
    if not src.exists():
        import reportlab
        src = Path(reportlab.__file__).parent/'fonts'/(fallback+'.ttf')
    metrics.registerFont(TTFont(name,str(src)))

def width(s,font='R',sz=11):
    return metrics.stringWidth(s,font,sz)


class Book:
    def __init__(self, count):
        OUT.parent.mkdir(exist_ok=True,parents=True)
        self.c = canvas.Canvas(str(OUT),pagesize=(WIDTH,HEIGHT),invariant=1)
        self.c.setSubject(f'Fees, conditional lower bounds and engineering comparisons across {count} cases')
        self.c.setCreator('Dregg winter workshop')
        self.c.setTitle('What does verification have to cost? | Dregg winter workshop')
        self.c.setAuthor('Dregg winter workshop')
        self.c.setPageCompression(1)
        self.n = 0

    def box(self,x,y,w,h,color):
        self.c.setFillColor(colors.HexColor(color))
        self.c.rect(x,HEIGHT-y-h,w,h,fill=1,stroke=0)

    def text(self,x,y,value,sz=11,font='R',color=INK,right=False,limit=None):
        s=str(value)
        if limit and width(s,font,sz)>limit:
            sz=sz*limit/width(s,font,sz)
            assert sz>=8.25,(self.n,sz,s,limit)
        length=width(s,font,sz)
        assert (x-length if right else x)>0 and (x if right else x+length)<=WIDTH-1,(self.n,s)
        self.c.setFillColor(colors.HexColor(color))
        self.c.setFont(font,sz)
        fn = self.c.drawRightString if right else self.c.drawString
        fn(x,HEIGHT-y,s)
        return length

    def paragraph(self,x,y,s,w=L,sz=12,leading=17,color=QUIET,font='R'):
        for line in simpleSplit(s,font,sz,w):
            self.text(x,y,line,sz,font,color)
            y+=leading
        return y

    def page(self,section,title,sub,color=GREEN):
        if self.n:
            self.c.showPage()
        self.n+=1
        self.c.bookmarkPage(f'p{self.n}')
        self.c.addOutlineEntry(title,f'p{self.n}')
        self.box(0,0,WIDTH,HEIGHT,PAPER)
        self.box(0,0,WIDTH,5,color)
        self.text(PAD,33,'DREGG   /   WINTER WORKSHOP',10,'B',color)
        self.text(END,33,section.upper(),10,'B',QUIET,True)
        self.text(PAD,81,title,27,'SB',INK,limit=L)
        assert self.paragraph(PAD,110,sub,sz=12,leading=16)<=161
        self.box(PAD,838,L,0.8,RULE)
        self.text(PAD,857,'15 DEC 2026     /     LOCAL MEASUREMENTS     /     FIXED PRICE SCENARIO',9,'B',QUIET)
        self.text(END,857,f'{self.n:02}    /    {len(TITLES)+5}',10,'B',color,True)

    def note(self,y,title,body,fill=LIGHT):
        self.box(PAD,y,L,94,fill)
        self.text(PAD+14,y+23,title,12,'B',INK,limit=L-28)
        last=self.paragraph(PAD+14,y+44,body,L-28,11.2,14.7)
        assert last<=y+101,(title,last-y)

    def heading(self,y,title):
        self.text(PAD,y,title,15,'B',INK)

    def explain(self,y,title,body):
        self.heading(y,title)
        return self.paragraph(PAD,y+23,body,L,12,17)

    def bar(self,x,y,top,bottom,w,color=GREEN):
        assert 0<bottom<=top
        self.box(x,y,w,7,RULE)
        self.box(x,y,w*float(bottom/top),7,color)

    def jump(self,x,y,s,to,color=GREEN):
        size = self.text(x,y,s,10.5,'B',color)
        rect=(x,HEIGHT-y-4,x+size,HEIGHT-y+11)
        if isinstance(to,int):
            self.c.linkRect('',f'p{to}',rect,relative=0,thickness=0)
        else:
            self.c.linkURL(to,rect,relative=0,thickness=0)


def intro(b,rows):
    b.page(f'Cost atlas    /    {len(rows)} scenarios','What does verification have to cost?',
           'The answer depends on what must stay fixed. Each teal bar shows how much of today’s fee is explained by a specific constraint. The rest includes useful work as well as avoidable overhead.')
    b.text(PAD,167,'SELECTED JOBS',10,'B',QUIET)
    for x,title in [(422,'FEE'),(517,'BOUND'),(END,'FEE / BOUND')]:
        b.text(x,167,title,10,'B',QUIET,True)
    labels=[(1,'Ethereum private transfer','Fixed bytes and nine transactions'),
            (4,'Atomic quote, both legs','Two verified legs and final exchange'),
            (46,'64 independent Powercall results','Registered root and 65 new storage entries'),
            (55,'Hiding WHIR opening','One polynomial opening, Johnson128'),
            (67,'Solana private transfer','Fixed packet size and compute work'),
            (91,'Eight zkLean statements','One warm proof and its packet schedule')]
    for i,(row_id,title,caption) in enumerate(labels):
        r=rows[row_id-1]
        y=191+i*57
        b.text(PAD,y,title,12.3,'B')
        b.text(PAD,y+16,caption,10.5,'R',QUIET)
        b.text(422,y,usd(r['fee_usd']),12.3,'B',INK,True)
        b.text(517,y,usd(r['bound_usd']),12.3,'B',GREEN,True)
        b.text(END,y,f"{r['multiple']:.2f}x",13,'B',INK,True)
        b.bar(PAD,y+25,r['fee_usd'],r['bound_usd'],L)
    b.note(534,'What “shared verification” bought us',
           'One relay rebuilt a common Merkle tree and reused it across 64 individually checked results. One result could be taken early. The fee fell from $4.63 to $2.57. The portal still relied on an approved root. The two sides of a trade still have to execute together.')
    b.heading(663,'Jump to a section')
    for j,(name,num) in enumerate([('Physics and information',2),('What the proof must carry',3),('How to read the bounds',4),
                                   ('EVM wallets and host actions',5),('Batching and proof checks',8),('Solana fees and capital',12),
                                   ('Inference and upgrades',15),('Funded verification experiments',17),('DirectP3Lab experiments',18),('Sources and reproduction',19)]):
        b.jump(PAD+(j%2)*310,688+(j//2)*19,f'{num:02}    {name}',num)
    b.paragraph(PAD,789,'Prices use $1,399.855 per ETH, 0.758122594 gwei, $56 per SOL and no priority bid. Totals exclude setup unless stated. Scenarios overlap. Adding the rows would double count.',sz=11.1,leading=15)


def foundations(b):
    b.page('Method    /    01','Physics limits energy and time',
           'A fee buys inclusion, replicated computation, state and ordering. Energy, information and latency have different units. There is no justified multiplier from gas to a law of nature.')
    y=b.explain(172,'01     Erasing information',
        'At 300 K, resetting one initially unknown, unbiased bit in the ideal Landauer setting has a minimum average heat of kT ln 2, about 2.87 x 10^-21 joules. This counts irreversibly discarded information. Copying a byte, performing a gate and erasing a bit are different events. [1, 2]')
    b.note(y+4,'A deliberately artificial scale check',
        'Imagine erasing one unknown bit for every bit of the 385,060-byte payment payload. That gives 8.84 x 10^-15 J. We did not measure that many erasures. There is no defensible energy-to-fee ratio for this payment.')
    y=b.explain(y+136,'02     Moving information',
        'Across 1,000 km, light takes at least 3.34 ms one way in vacuum. A necessary round trip costs at least 6.67 ms before computation, routing or consensus. These local runs had no specified physical separation, so this example cannot measure their latency gap. [1]')
    y=b.explain(y+26,'03     Delivering a distinct result',
        'If the receiver must distinguish M possibilities from the same prior state, an exact fixed-length one-way message needs at least ceil(log2 M) bits. There are only 2^b possible b-bit messages. The receiver’s side information decides which M matters.')
    b.note(y+9,'Example from the wallets',
        'A fresh unknown 24-byte salt has 192 bits of uncertainty under a uniform model. A receiver who chose it for an invoice and kept it needs zero additional salt bits. Both still need authenticated evidence that the note landed.')
    b.paragraph(PAD,719,'A 77,216-byte proof takes 0.618 ms to serialize at 1 Gbit/s before headers. This comparison fixes the link rate. It says nothing about network queuing, wallet computation or finality.',sz=11.6,leading=16)
    b.paragraph(PAD,795,'Use physical limits to check what a claim means. Use a measured network tariff or a fixed algorithm to decide what to optimize.',sz=11.3,leading=15,color=INK,font='B')

    b.page('Method    /    02','Two places where counting is sharp',
           'We can prove something close to optimal for a narrow representation while the end-to-end payment remains expensive. These are conditional statements about storage and communication.')
    b.explain(165,'01     Exactly 27 words per sampled column',
        'The accepted GF320 row format has 32 symbols over GF64 in each column. Its known weighted sum supplies five independent GF64 equations. With the weights and sum fixed, the solution has 27 free symbols, or 1,728 bits. Exact lossless recovery for the full fiber needs at least 216 bytes. The codec sends exactly that many. [3]')
    b.text(PAD,286,'ARCHIVED 77,072-BYTE PROOF    /    42 DISTINCT QUERIES',10,'B',QUIET)
    x=PAD
    for n,color in [(9072,GREEN),(23328,BLUE),(44672,INK)]:
        w=n/77072*L
        b.box(x,302,w,18,color)
        x+=w
    for j,(label,v,c) in enumerate([('Sample words',9072,GREEN),('486 siblings',23328,BLUE),('Other fields',44672,INK)]):
        b.text(PAD+205*j,342,f'{label}   {v:,} B',10.7,'B',c)
    y=b.paragraph(PAD,371,'The 42-column count assumes independent sample values on the unrestricted matrix. Interpolation is possible since 42 is below 456. Fixed-sum perturbations can be interpolated in the kernel. Additional valid-witness constraints or correlated side information could change that bound. This archived packet is separate from the fresh transaction sample on page 5.',sz=11.6,leading=16)
    y=b.explain(y+23,'02     Remembering a million spent identifiers',
        'A self-contained exact set of n distinct 256-bit nullifiers must distinguish all binomial(2^256, n) possible sets. At one million entries the count costs about 237.51 bits per entry. An idealized list storing just 256 bits per value is 1.08x that limit. Indexing, tree nodes and host overhead are additional.')
    b.note(y+8,'Moving the data changes the service',
        'A short root can authenticate a set with external witnesses. Those witnesses or the data needed to reconstruct them must still be available. The counting argument applies only when the retained state itself answers every exact membership question.')
    b.paragraph(PAD,722,'The same reasoning applies to a batch of independent results. With 64 results that can each be consumed once in any order, there are 2^64 possible spent subsets. Distinguishing them locally takes at least 64 bits if the ordered roster is already known.',sz=11.5,leading=15)
    b.paragraph(PAD,792,'Public proof lower bounds also depend on the verifier and soundness model. A theorem about a family of random-oracle arguments does not give a universal byte minimum for this fixed payment. [4]',sz=11.4,leading=16)

    b.page('Method    /    03','What each multiple holds fixed',
           'The colored fraction on network pages is the stated bound divided by the measured fee. A 2.0x ratio means at most half the fee can disappear under those assumptions. Achievable savings may be much smaller.')
    y=b.explain(167,'EVM     Keep every byte and transaction boundary',
        'For each ordinary call, count one token per zero byte and four per nonzero byte. Osaka’s calldata benchmark is 21,000 + 10 times the tokens. Sum it across the exact successful calls. The ordinary intrinsic component is 21,000 + 4 times the tokens. These are alternatives in the gas calculation, never two charges to add. [5]')
    y=b.explain(y+19,'EVM + slots     Also keep known fresh writes',
        'For the indicated portal and registry calls we add 22,100 gas per counted cold zero-to-nonzero slot to the ordinary intrinsic term, then take the larger of that and the calldata benchmark. These calls use no access list and receive no refunds. We count only identified writes. Other rows use bytes alone. [6]')
    y=b.explain(y+19,'Solana     Keep the work and packet budget',
        'Divide measured compute by 1.4M units, rounding up. When matched proof sizes are known, also divide them by the local 4,096-byte v1 packet size, rounding up. Take the larger count, since one packet can both upload and compute. This ignores headers. The saved devnet upload uses a separate 1,232-byte comparison. [7]')
    y=b.explain(y+19,'Host     Compare with one hypothetical memory pass',
        'Assume a sustained 50 GB/s and one full sequential read of the published bytes. Check time divided by this reference shows scale only. A separate 1 Gbit/s column gives serialization time for the same bytes. Caching, selective reading, concurrency and hardware can all change the comparison.')
    b.note(y+7,'How I would use the numbers',
        'Start with high-cost rows where the fixed constraint explains little. For a row near its bound, change the service, stored representation, batching or proof format first. A low floor alone never shows a cheaper protocol exists.')
    assert y<727,y

# All comparisons below are separate histories. The page order follows
# the calculator's stable groups. Long labels are fitted to one cell.
STORIES = [
    ('Payment transport alone exceeds $15',
     'A fresh proof changed the exact gas bill slightly. Sending the same 385,060 bytes across nine calls costs at least $16.29 at the fixed quote. The recipient’s independent exit needs another proof.'),
    ('Immediate publication is cheaper for one deposit',
     'One deposit with its root cost 154,582 gas. Separating publication took 182,560. When a recipient can wait, grouping deposits makes publication much cheaper per note.'),
    ('Opening escrow is already dominated by storage',
     'The first asynchronous request writes eleven fresh slots. Its byte and slot bound is 266,396 gas, against 278,328 observed. Changing how the request is stored is more promising than shaving arithmetic.'),
    ('$0.0214 per bundled note at 64',
     'One 64-note deposit group cost $1.37 instead of $6.75 across individual transactions. The 79.7% saving comes from sharing execution, publication and framing. Deposit amounts stay public.'),
    ('One early result did not spoil the other 31',
     'The 64-result group used $2.57 with registration, about $0.0401 per result. Reconstructing paths once reduced the common-root total by 44.5%. Independent use remains available.'),
    ('Small packets can be expensive to verify',
     'The 12,366-byte bridge fold used 11.67M gas. The 57,260-byte hiding WHIR opening used 3.14M. These prove different things. The fold has much more distance to its byte bound.'),
    ('The opening fits, the payment equation still fails',
     'The GF192 trial fit under $30 over two transactions. GF256 required three. A matching prover, witness privacy, a security argument and a successful vault spend remain necessary.'),
    ('$31.99 in refundable stage capital for a 1.4-cent fee',
     'The first native transfer also retained $0.08306 in state. Through exit, the larger sequential stage was $32.04. An independent sponsor can supply and reuse this reserve. Fees and permanent accounts still need a payer.'),
    ('10.4 cents in fees and $98.86 temporarily held',
     'The archive includes 244 uploads, 124 verification calls, two initializations, a freeze and settlement. Payload comparisons here assume legacy capacity. The account closed and $0.04038 equivalent stayed in the marker.'),
    ('One proof can cover eight independent statements',
     'Eight zkLean statements together use 49 packets, against 256 for eight copies of the single test. The shared 161,996-byte proof alone needs at least 40 local v1 packets.'),
    ('A faster verifier can still be slow to deliver',
     'At 1 Gbit/s, 4,721,605 bytes occupy 37.77 ms of link time. Committed activations reduce this to 6.34 ms. The experiments differ in their disclosure model and proving work.'),
    ('A smaller public capacity cut HOL proving time by 9.1x',
     'At the same Everyday80 statement the narrower public class reduced proving from 81.67 to 8.99 s. Checking improved only from 21.26 to 18.13 ms. The size class itself must be safe to publish.'),
    ('Include the recipient’s withdrawal',
     'The Everyday80 input experiment used four calls for transfer, one to publish and four to withdraw. The nine calls used 118,066,728 gas. The quote with all four exits took 27 calls.'),
    ('A smaller proof takes longer in this run',
     'Log inverse rate 8 used about 26.10M gas through exit and 12.83 seconds of browser proving. The first folded rate 5 capture used 28.77M gas and 2.50 seconds. These are individual local runs.'),
]


def group(b,n,rows):
    subset = [r for r in rows if r['group']==n]
    chain = subset[0]['family']
    host = chain=='Host'
    sol = chain=='Solana'
    color = GOLD if host else BLUE if sol else GREEN
    label,cap = CONCLUSIONS[n-1]
    b.page(f'{chain}    /    {subset[0]["id"]} - {subset[-1]["id"]}',TITLES[n-1],cap,color)
    y0 = 167
    b.text(PAD,y0,'ID',9,'B',QUIET)
    b.text(PAD+31,y0,'OPERATION   /   EVIDENCE',9,'B',QUIET)
    if host:
        heads = [(307,'BYTES'),(369,'PROVE s'),(436,'CHECK ms'),(493,'LINK ms'),(559,'READ ms'),(END,'CHECK / READ')]
    else:
        heads = [(280,'TX'),(367,'CU' if sol else 'GAS'),(442,'USD'),(511,'BOUND $'),(569,'RATIO'),(END,'SHARE')]
    for x,s in heads:
        b.text(x,y0,s,9,'B',QUIET,True)
    b.box(PAD,176,L,1,color)
    step=min(46,500/len(subset))
    for j,r in enumerate(subset):
        y=177+j*step
        if j%2==0:
            b.box(PAD,y,L,step,WHITE)
        mid=y+step/2
        b.text(PAD+3,mid+3.5,r['id'],9,'B',color)
        b.text(PAD+31,mid-1,r['name'],11,'B',INK,limit=191)
        b.text(PAD+31,mid+11,r['evidence'],9.1,'R',QUIET,limit=191)
        if host:
            fields = [f"{r['bytes']:,}",f"{r['prove_ms']/1000:.3f}",f"{r['verify_ms']:.2f}",
                      f"{r['link_ms']:.2f}",f"{r['read_ms']:.4f}",f"{r['multiple']:,.0f}x"]
            for (x,_),val in zip(heads,fields):
                b.text(x,mid+4,val,10.5,'R',INK,True)
        else:
            x=280
            b.text(x,mid+4,r['transactions'],10.6,'R',INK,True)
            b.text(367,mid+4,f"{r.get('cu',r.get('gas')):,}",10.6,'R',INK,True)
            b.text(442,mid+4,usd(r['fee_usd']),11,'B',INK,True)
            b.text(511,mid+4,usd(r['bound_usd']),10.5,'B',color,True)
            b.text(569,mid+4,f"{r['multiple']:.2f}x",10.4,'R',INK,True)
            b.bar(582,mid-2,r['fee_usd'],r['bound_usd'],END-582,color)
    y=y0+step*len(subset)+25
    if host:
        key = 'Link = one 1 Gbit/s transfer. Read = one 50 GB/s scan. Both are hypothetical reference times.'
    elif sol:
        key = 'Bound = fewer packets at fixed work. Bar = bound / fee. Fees exclude stage funding and rent.'
    elif n==14:
        key = 'Bound = recorded calldata. Each through-exit total includes row 123 once. Setup excluded.'
    elif n==13:
        key = 'Bound = measured calldata plus base gas only for the unrecorded publication payloads in 116 and 119.'
    else:
        key = 'Bound = same calldata. Bar = bound / fee. Includes fresh slots on rows 015-021 and 033-047.'
    b.text(PAD,y,key,10,'R',QUIET,limit=L)
    if n in (4,5):
        b.text(PAD,y+16,'Fees are for the whole group. Tx includes registration when a registry is used.',10,'R',QUIET)
    elif host:
        b.text(PAD,y+18,'Check / read is a bandwidth comparison only. It cannot predict an attainable improvement.',10,'R',QUIET)
    if len(subset)<10:
        help_y = max(y+46,520)
        b.heading(help_y,'Where I would spend effort')
        b.paragraph(PAD,help_y+22,label,sz=12.3,leading=17)
        if n in (2,4,9,11,12):
            detail = {
                2:'Rows 008 and 009 produce a fresh ETH note. The two transfer calls for the sweep test pay a deposit address and then move its balance into the vault. The final call publishes that root.',
                4:'For 64 notes the bundle costs $0.0214 per note, compared with $0.1055 for independent publication. The first bundled note on its own costs more because it also pays for the helper call.',
                9:'The disclosed-choice test removed a separate proof for a one-bit public choice. A policy with a secret input must retain the appropriate privacy proof.',
                11:'For the four examples above, the measured checks take 168 to 616 times the idealized duration of a single memory pass. This measures how little a bandwidth-only explanation covers.',
                12:'Right-sizing reduced the Lean floor proof from 28.34 to 15.18 seconds and the replacement proof from 32.15 to 15.04 seconds. Both still include all required rules.'
            }[n]
            assert b.paragraph(PAD,help_y+51,detail,sz=11.3,leading=15)<709

        if n==1:
            b.paragraph(PAD,help_y+51,'Keeping the nine calls, a $30 target allows 22.02M gas for execution after the ordinary intrinsic term. The measured 95.33M must fall by at least 4.33x. Meeting individual call budgets could require more.',sz=11.3,leading=15)
        elif n==7:
            b.paragraph(PAD,help_y+51,'Rows 065 and 066 retain the same 579 arithmetic outputs. The better Keccak layout saved 67,888 gas in the control, around seven cents. It has no authority to debit a note.',sz=11.3,leading=15)
    b.note(711,*STORIES[n-1])
    b.text(PAD,823,'Evidence   /   '+LINKS[n-1],9,'R',QUIET,limit=L)


def sources(b):
    b.page('Notes    /    Sources','Evidence and assumptions',
           'Numbers are from the winter workshop on 15 December 2026. The browser reruns vary with proof randomness. EVM fees use the same sample as the byte counts. Published rates are scenario inputs.')
    b.explain(162,'Scope of the tests',
        'Chrome and local Osaka Anvil settled the private payments, quotes and exits with test credentials. Anvil also executed public calls and checked proof fixtures. The Solana entries use signed local tests plus a saved devnet history. The measurements establish no public landing time, production privacy or live market price.')
    b.explain(272,'What the bound leaves out',
        'EVM lower bounds count exact calldata plus selected writes, without assuming a cheaper verifier exists. Solana bounds hold CU fixed and count known payload bytes where available. They omit transaction headers and most ordering constraints. The concurrent cost of maintaining several open stages can exceed a single peak.')
    b.explain(381,'Where to inspect the work',
        'The CSV records raw fees, reserve balances, reference times and the basis of each comparison. The workshop repository contains docs/notes/workshop-wire.json, verification-costs.json and the named notes on each page. Rebuild the tables with dreggference/scripts/cost_floors.py.')
    b.heading(496,'Technical references')
    links=[
        ('[1] NIST, SI defining constants including k and c','https://www.nist.gov/pml/special-publication-330/sp-330-section-2'),
        ('[2] Bérut et al., experimental verification of Landauer’s principle','https://www.nature.com/articles/nature10872'),
        ('[3] Workshop row_recover.rs and row-argument.md, local references on page 3',3),
        ('[4] Haitner, Nukrai and Yogev, Lower Bound on SNARGs in the Random Oracle Model','https://opencryptology.org/2022/178/versions/20220518T132115Z.pdf'),
        ('[5] EIP-7623, transaction data pricing','https://eips.ethereum.org/EIPS/eip-7623'),
        ('[5] EIP-7825, 16,777,216 gas per transaction','https://eips.ethereum.org/EIPS/eip-7825'),
        ('[6] EIP-2200, storage accounting','https://eips.ethereum.org/EIPS/eip-2200'),
        ('[6] EIP-2929, cold storage access','https://eips.ethereum.org/EIPS/eip-2929'),
        ('[7] Solana, base signature fees','https://solana.com/docs/core/fees'),
        ('[7] Solana, compute limits','https://solana.com/docs/core/fees/compute-budget'),
        ('[7] Solana, transaction formats','https://solana.com/docs/core/transactions')]
    for i,(s,url) in enumerate(links):
        b.jump(PAD,521+i*22,s,url)
    b.paragraph(PAD,783,'Local evidence for [3] lives under dsig-v2/crates/dsig-binfield/src/row_recover.rs and docs/foundations/row-argument.md. Nullifier counting assumes unrestricted possible sets. Source links above open the public specifications and papers.',sz=10.7,leading=14)


if __name__=='__main__':
    rows=catalog()
    b=Book(len(rows))
    intro(b,rows)
    foundations(b)
    for n in range(1,len(TITLES)+1):
        group(b,n,rows)
    sources(b)
    assert b.n==len(TITLES)+5
    b.c.save()
