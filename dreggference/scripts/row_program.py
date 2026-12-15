"""Compile JSP2 public equations to hash-linked RowPage arithmetic.
Inputs are slices of the authenticated transcript, proof and statement.
"""
from functools import reduce
from operator import xor
from pathlib import Path
import gzip
import struct
import re
from row_slots import CONSTANTS, build
from row_word import PLAN, mul, tape

ROOT = Path(__file__).resolve().parents[2]
KECCAK = (ROOT/'dsig-v2/crates/dsig-field/src/keccak.rs').read_text()
RC = [int(x,16) for x in re.findall(r'0x[0-9a-fA-F]+', KECCAK.split('pub const RC:')[1].split('];')[0])]
RHO = [int(x) for x in KECCAK.split('pub const RHO:')[1].split('= [')[1].split('];')[0].split(',')]
assert len(RC)==24 and len(RHO)==25
P = 264*64
S = P+23392

class Node(int):
    def op(self,kind,b):
        assert isinstance(b, Node)
        a = self
        if kind < 2 and a>b:
            a,b=b,a
        key = kind,a,b
        if key not in memo:
            memo[key]=Node(len(inputs)+len(ops))
            ops.append(key)
        return memo[key]

    def __xor__(self,b):
        if self==zero: return b
        if b==zero: return self
        if self==b: return zero
        return self.op(0,b)

    def __mul__(self,b):
        if self==zero or b==zero: return zero
        if self==one: return b
        if b==one: return self
        return self.op(1,b)


def total(values):
    return reduce(xor, values, zero)


def prod(values):
    return reduce(lambda a,b:a*b,values,one)


def eq(point):
    v=[one]
    for x in point:
        hi=[a*x for a in v]
        v=[a^b for a,b in zip(v,hi)]+hi
    return v


def match(a,b):
    return prod(one^x^y for x,y in zip(a,b))


def prefix(a,b,count):
    out=zero
    high=one
    for j in reversed(range(len(a))):
        low=(one^a[j])*(one^b[j])
        if count>>j&1:
            out ^= high*low*match(a[:j],b[:j])
            high *= a[j]*b[j]
        else:
            high *= low
    return out


def word():
    r=ch[12:30]
    rho=ch[31:50]
    gate=match(tau[:6],r[:6])*prefix(tau[6:],r[6:],2195)
    reg=[zero]*991
    reg[6:8]=[ch[30],one]
    for off, point in [(8,r[:6]),(72,rho[:6]),(136,r[6:12]),(200,r[12:]),
                       (264,rho[12:18]),(392,r[6:9]),(400,rho[6:9]),(408,r[9:12]),
                       (416,rho[9:12]),(424,r[:3]),(432,rho[:3]),(440,r[3:6]),(448,rho[3:6])]:
        reg[off:off+(1<<len(point))]=eq(point)
    # Keep the shared compact Solana plan and its paired equality maps.
    reg[264:328]=[v*(one^rho[18]) for v in reg[264:328]]
    reg[72:136]=eq(rho[6:9]+r[6:9])
    reg[328:392]=eq(rho[9:12]+r[9:12])
    program=iter(i for i, in struct.iter_unpack('<H',PLAN.with_name('jsp2_sbf.bin').read_bytes()))
    def operand():
        v=zero
        for j in program:
            v ^= reg[j&32767]
            if j&32768: return v
        raise ValueError('unterminated word expression')
    for i in program:
        v=operand()*operand()
        reg[i&32767]=v if i&32768 else reg[i]^v
    p=ch[59:78]
    wiring=match(wire[:6],p[:6])*prefix(wire[6:],p[6:12],44)*prod(one^x for x in p[12:])
    weights=eq(wire[6:])
    target=total(w*v for w,v in zip(public,weights))
    return gate,reg[1],reg[2],wiring,target


def keccak_layer(j,u,beta):
    """The same public polynomial is evaluated at six distinct points."""
    w=eq(j[6:])
    projected=[]
    for i in range(25):
        x,y=i%5,i//5
        base=5*((2*x+3*y)%5)
        projected.append(w[base+y]^beta*(w[base+(y+4)%5]^beta*w[base+(y+3)%5]))
    first=u[5]^j[5]
    rot=[one^first,first]
    for k in reversed(range(5)):
        carry=u[k]*(one^j[k])
        nxt=[]
        for i,v in enumerate(rot):
            mix=(u[k]^j[k])*v
            nxt.extend([v^mix,mix^carry*(v^rot[(i+1)%len(rot)])])
        rot=nxt
    w=eq(u[6:])[:25]
    columns=[total(w[i::5]) for i in range(5)]
    weight=total(projected[i]*((w[i]^columns[(i+4)%5])*rot[t]^
                          columns[(i+1)%5]*rot[(t+1)%64]) for i,t in enumerate(RHO))
    return weight,projected


def keccak():
    weights=[]
    shifts=[]
    for layer in range(7):
        j=top[:11] if layer==0 else ch[78+20*layer:89+20*layer]
        off=210 if layer==6 else 98+20*layer
        u=ch[off:off+11]
        if layer==0:
            weights.append(prefix(j,u,1600))
            projected=[prod(one^x for x in j[6:])]
        else:
            weight,projected = keccak_layer(j,u,ch[89+20*layer])
            weights.append(weight)
        if layer==6: break
        bits=eq(j[:6])
        sel=top[-2:] if layer==0 else ch[76+20*layer:78+20*layer]
        sums=[]
        for seg in range(4):
            mask=RC[6*seg+5-layer]
            parts=[]
            for i in ([0] if layer==0 else [0,1,4,6,9,11,14,16,19,21,24]):
                t=RHO[i]+int(i%5==4)
                parts.append(projected[i]*total(bits[(k+t)%64] for k in range(64) if mask>>k&1))
            sums.append(total(parts))
        shifts.append(total(a*b for a,b in zip(eq(sel),sums)))
    return weights,shifts


def padding():
    mask=(1<<64)-1
    states=[]
    for i,rc in enumerate(RC):
        if i%6==0: a=[0]*25
        cols=[reduce(xor,a[k::5]) for k in range(5)]
        b=[0]*25
        for k,t in enumerate(RHO):
            x,y=k%5,k//5
            c=cols[(x+1)%5]
            v=a[k]^cols[(x+4)%5]^((c<<1)&mask)^(c>>63)
            b[y+5*((2*x+3*y)%5)]=((v<<t)&mask)^(v>>(64-t))
        a=[v^(~b[k//5*5+(k+1)%5]&b[k//5*5+(k+2)%5]) for k,v in enumerate(b)]
        a[0]^=rc
        if i%6==5: states.append(a)
    return states


def shifts(x, r, lengths):
    """For each run length, tabulate low address difference weights.

    A run at 32*h + s contributes the entries for a-c = s or s-32,
    scaled by the high address weights h and h+1. Here a is the low
    address and c the lane within the run. Split [0,length) into
    aligned power-of-two blocks and reuse the low-bit correlations.
    """
    tables = {length: [zero]*64 for length in lengths}
    diff = {0: one}
    for k in range(5):
        half = 1 << k
        for length, table in tables.items():
            if not length & half:
                continue
            start = length & -(half << 1)
            scale = prod(v if start>>i&1 else one^v for i,v in enumerate(r[k:], k))
            for j, weight in enumerate(eq(x[k:])):
                factor = scale * weight
                for d, value in diff.items():
                    table[32+half*j-start+d] ^= factor*value
        if k == 4:
            break
        # An equal bit has weight 1+x+r. The two unequal weights are
        # x+rx and r+rx. Their sum with the equal weight is one.
        both = r[k]*x[k]
        nxt = {d:zero for d in range(1-2*half, 2*half)}
        for d,value in diff.items():
            lo = value*(r[k]^both)
            hi = value*(x[k]^both)
            nxt[d-half] ^= lo
            nxt[d] ^= value^lo^hi
            nxt[d+half] ^= hi
        diff = nxt
    return tables


def pointer():
    raw=gzip.decompress((ROOT/'dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16_q.jsp.gz').read_bytes())
    ports=[]
    offset=4
    for i in range(48):
        port=[]
        for _ in range(5 if i<42 else 3):
            port.append(struct.unpack_from('<25I',raw,offset))
            offset+=100
        ports.append(port)
    beta=ch[221]
    low=eq(ch[228:233])
    high=eq(ch[233:241])
    weight=pad=zero
    for is_input in (True,False):
        point=ch[210:221]+ch[190:196] if is_input else top[:17]
        lane=eq(point[6:11])
        port=eq(point[11:])
        bits=match(point[:6],ch[222:228])
        if not is_input:
            bit=eq(point[:6])
            for segment,state in enumerate(padding()):
                missing=one^total(port[:42 if segment<2 else 48])
                z=total(lane[i]*total(bit[k] for k in range(64) if w>>k&1) for i,w in enumerate(state))
                pad=pad*beta^missing*z
        runs = shifts(ch[228:233], point[6:11], [17,25] if is_input else [25])

        def run(length, base):
            h, s = divmod(base, 32)
            table = runs[length]
            return high[h]*table[32+s] ^ high[h+1]*table[s]

        def gather(addresses):
            first = addresses[0]
            if addresses == tuple(range(first,first+25)):
                return run(25, first)
            assert addresses[:17] == tuple(range(first, first+17))
            tail = addresses[17]
            if addresses[17:] == (tail,)*8:
                capacity = total(lane[17:25])*low[tail&31]*high[tail>>5]
            else:
                assert addresses[17:] == tuple(range(tail,tail+8))
                capacity = run(25,tail-17)^run(17,tail-17)
            return run(17,first)^capacity

        for seg in range(4):
            w=zero
            for i in range(42 if seg<2 else 48):
                state=seg+int(not is_input)-(2 if i>=42 else 0)
                w ^= port[i]*gather(ports[i][state])
            weight=weight*beta^bits*w
    return weight,pad


def decrement(x, y):
    """Equality mass at y = x - 1, partitioned by final borrow."""
    clear, borrow = zero, one
    for a, b in zip(x, y, strict=True):
        both = a*b
        clear = clear*(one^a^b) ^ borrow*(a^both)
        borrow *= b^both
    return clear, borrow


def transfer(z, r):
    # The ReservedLayout maps 64 aligned pieces. Evaluate the consecutive
    # spans with a borrow, as in dsig-solana-wire/src/row_bank/batch.rs.
    common = match(z[:11], r[:11])
    e11 = one^z[11]^r[11]
    e12 = one^z[12]^r[12]
    h00,h01,h10,_ = eq(r[18:20])

    # Upper halves in rows 15..30 and 31..46, plus row 47.
    pos, wrap = decrement(z[13:17], r[14:18])
    group = pos*(h10 ^ z[18]*(h10^h01)) ^ wrap*(h01 ^ z[18]*(h01^h00))
    second = z[17]*(one^z[18])
    upper = (one^z[17])*group ^ second*wrap*h10

    # The next 30 half-blocks start at column 64 of rows 16..45.
    clear, borrow = decrement(z[13:16], r[15:18])
    lower = (clear ^ (clear^borrow)*z[16])*h01 ^ clear*z[16]*h10
    middle = second*lower*(one^z[12]^r[14])*e11

    # The last 32 words occupy a short block in row 46.
    tail = z[17]*z[18]*prod(one^x for x in z[11:17])
    tail *= (one^r[11])*h10*(one^r[14])*prod(r[15:18])
    return common*(upper*r[13]*e11*e12 ^ (middle^tail)*r[12]*(one^r[13]))


def sends():
    for off,count in [(32,57),(2320,39),(3888,1),(3928,1),(4032,40),
                      (5672,342),(19384,39)]:
        yield from range(off,off+count*40,40)
    for i in range(6):
        yield 20952+40*i
        yield 21192+40*i
    yield from range(21744,23344,40)


def initial_weight(scale, point):
    # Match the exact reverse recurrence in row_slots.build(). Memoizing
    # these prefix products then shares them with the slot computation.
    for x in reversed(point):
        scale *= x
    return scale


def compile_bank(*, expose_maps=False):
    global inputs,ops,memo,zero,one,ch,tau,top,wire,public
    inputs=[]
    ops=[]
    memo={}
    def take(offset):
        inputs.append(offset)
        return Node(len(inputs)-1)
    zero,one,two,three,inv3,inv6=[take(65535-i) for i in range(6)]
    ch=[take(64*i) for i in range(264)]
    tau=[take(40*i) for i in range(18)]
    top=[take(78*64+40*i) for i in range(19)]
    wire=[take(51*64+40*i) for i in range(12)]
    public=[take(S+509+40*i) for i in range(44)]
    opened=[take(P+3968)]+[take(P+21432+40*i) for i in range(6)]
    value=take(P+23344)
    gate,const,inner,wiring,target=word()
    weights,shifts=keccak()
    link,pad=pointer()
    power=[one]
    for _ in range(26):
        power.append(power[-1]*ch[263])
    batch=initial_weight(power[26], ch[243:263])
    gamma=ch[242]
    ptr=power[13]
    for x in reversed(ch[222:241]):
        ptr = ptr*inv3*x*(x^two)
    beta=ch[221]
    links = [ptr]
    for _ in range(7):
        links.append(links[-1]*beta)
    bottom = power[12]*weights[6] ^ total(links[4:])
    terms=[gate^power[3]*ch[50],inner*power[1]^batch,wiring*power[5]^batch*gamma,
           link*power[13]^batch*gamma*gamma]
    terms.extend(weights[i]*power[6+i]^power[15+2*i]*ch[241] for i in range(6))
    terms.append(bottom)
    regs=[one,two,three,inv3,inv6]+ch+top[11:]+opened+terms
    count,program,index=build()
    assert len(regs)==count
    for op,a,b in program:
        regs.append(regs[a]*regs[b] if op else regs[a]^regs[b])
    slots=[regs[i] for i in index]
    residual=const*initial_weight(power[1],ch[31:50])^target*power[4]^pad*ptr
    residual ^= power[2]*opened[0]
    for i in range(6):
        residual ^= power[14+2*i]*(opened[1+i]^ch[241])
        residual ^= shifts[i]*initial_weight(power[6+i],ch[98+20*i:109+20*i])
    a,b,c=[transfer(ch[j:j+19],ch[243:263]) for j in (31,59,222)]
    residual ^= power[26]*value*(a^gamma*(b^gamma*c))
    # RowPage.rowResidual handles the final dot from the proof prefix.
    outputs=[residual]+slots
    if expose_maps:
        return [gate,const,inner,wiring,target,*weights,*shifts,link,pad,a,b,c],outputs
    return outputs


def encode_page(live, page, after, loaded):
    """Assign each temporary a slot until its last read, then reuse it.

    An input can be forwarded from immutable calldata after its scratch
    slot is reused. The preceding page places touched inputs first, so the
    EVM expands only that prefix into five ABI words.
    """
    import heapq
    last = {v: i for i,(_,a,b,_) in enumerate(page) for v in (a,b)}
    forwarded = {v: i for i,v in enumerate(live)}
    for v in after:
        if v not in forwarded:
            last[v] = len(page)
    loc = {v: i for i,v in enumerate(live[:loaded])}
    size = loaded
    free = []
    data = bytearray(struct.pack('>HHHH',len(live),len(page),len(after),loaded))
    for i,(kind,a,b,v) in enumerate(page):
        left, right = loc[a], loc[b]
        # Both operands are copied before the result is written.
        for arg in (a,b) if a != b else (a,):
            if last[arg] == i:
                heapq.heappush(free,loc.pop(arg))
        if free:
            dst = heapq.heappop(free)
        else:
            dst = size
            size += 1
        loc[v] = dst
        assert size <= 1638 and kind in (0, 1)
        data.extend(((kind<<39)|((5*left)<<26)|((5*right)<<13)|(5*dst)).to_bytes(5,'big'))
    for v in after:
        address = (0x8000 | forwarded[v]) if v in forwarded else loc[v]
        data.extend(struct.pack('>H',address))
    assert len(after)<=2800 and len(data)+40*len(live)<115000
    return bytes(data)


def partition_pages(kept, count, last, tower=False):
    """Minimize continuation bytes with an estimated Osaka gas bound.

    Score cuts every 32 instructions. An extra page carries about 125
    registers' worth of setup costs. Input and output costs include
    calldata and events. The margin covers memory expansion and framing.
    """
    from bisect import bisect_left
    from collections import Counter
    limit = 14_500_000
    # The tower pays a conversion at each end, but its MULMOD kernel
    # allows more products per transaction.
    product,start,finish = (3570,2700,2200) if tower else (6150,1500,1100)
    cuts = [0]
    sizes = [count]
    cost = [0]
    live = sum(i < count for i in last)
    ended = Counter(last.values())
    total = 0
    for i, (kind, _, _, v) in enumerate(kept, 1):
        total += product if kind else 470
        live += 1 - ended[v-count]
        if i % 32 == 0 or i == len(kept):
            cuts.append(i)
            sizes.append(live)
            cost.append(total)

    # Each entry records the minimum score and the preceding cut.
    best = [(0, -1)]
    for j in range(1, len(cuts)):
        threshold = cost[j] + sizes[j]*finish - limit
        candidates = ((best[i][0] + sizes[j] + 125, i)
                      for i in range(bisect_left(cost, threshold), j)
                      if cost[i] - sizes[i]*start >= threshold)
        best.append(min(candidates, default=(float('inf'), -1)))

    chunks = []
    end = len(cuts)-1
    while end:
        start = best[end][1]
        if start < 0:
            raise ValueError("no feasible page partition")
        chunks.append(kept[cuts[start]:cuts[end]])
        end = start
    return chunks[::-1]


def pages(outputs, tower=False):
    count=len(inputs)
    # Walk backwards once to drop dead operations and find last uses.
    last = {v:len(ops) for v in outputs}
    kept = []
    for i in reversed(range(len(ops))):
        if count+i in last:
            op,a,b=ops[i]
            last.setdefault(a,i)
            last.setdefault(b,i)
            kept.append((op,a,b,count+i))
    kept.reverse()
    chunks = partition_pages(kept, count, last, tower)
    live=list(range(count))
    loaded=len(live)
    for page_id,page in enumerate(chunks):
        if page_id+1 == len(chunks):
            after = outputs
            needed = set()
        else:
            following=chunks[page_id+1]
            boundary=following[0][3]
            needed={v for _,a,b,_ in following for v in (a,b) if v<boundary}
            after=[v for v in live+[row[3] for row in page] if last.get(v,-1)>=boundary-count]
            after.sort(key=lambda v:v not in needed)
        yield encode_page(live,page,after,loaded)
        live,loaded=after,len(needed)


def source_values(root,offsets):
    read=lambda n:(root/f'row-{n}.bin').read_bytes()
    pending=read('bind')
    from row_word import eq as wire_eq
    frames=tape(read('trace'),pending)
    statement=read('statement')
    lanes=wire_eq([int.from_bytes(frames[i:i+40],'little') for i in range(51*64,51*64+240,40)])
    projected=bytearray()
    for w, in struct.iter_unpack('<Q',statement[89:441]):
        image=reduce(xor,(v for j,v in enumerate(lanes) if w>>j&1),0)
        projected.extend(image.to_bytes(40,'little'))
    src=frames+read('proof')[:23392]+statement+projected
    return [([0]+CONSTANTS)[65535-i] if i>65000 else int.from_bytes(src[i:i+40],'little') for i in offsets]


def check(root,outputs):
    read=lambda n:(root/f'row-{n}.bin').read_bytes()
    pending=read('bind')
    values=source_values(root,inputs)
    for k,a,b in ops:
        x,y=values[a],values[b]
        values.append(mul(x,y) if k==1 else x^y if k==0 else ((x>>(k-2))&1)*y)
    sent=[v for i,v in enumerate(outputs[1:]) if i not in (97,521,524,527,530,533,536)]
    proof=read('proof')
    result=[values[i] for i in outputs]
    for coeff,off in zip(sent,sends(),strict=True):
        result[0] ^= mul(values[coeff],int.from_bytes(proof[off:off+40],'little'))
    expected=[pending[984:1024]]+[pending[i:i+40] for i in range(1040,139752,240)]
    bad=[j-1 for j,(v,w) in enumerate(zip(result,expected,strict=True)) if v!=int.from_bytes(w,'little')]
    print(root,'mismatches',bad[:30],len(bad))
    assert not bad


if __name__=='__main__':
    import sys
    out=compile_bank()
    print(len(inputs),len(ops),sum(k==1 for k,_,_ in ops),len(list(pages(out))))
    for directory in sys.argv[1:]:
        check(Path(directory),out)


def program_blocks(outputs, tower=False):
    import subprocess
    chain=bytes(32)
    blocks=[]
    for page in reversed(list(pages(outputs,tower))):
        block=chain+page
        blocks.append(block)
        chain=bytes.fromhex(subprocess.check_output(['cast','keccak','0x'+block.hex()],text=True).strip()[2:])
    return chain,blocks[::-1]


def compile_stages(scripts,root):
    outputs=compile_bank()
    chain,blocks=program_blocks(outputs)
    offsets=b''.join(struct.pack('>H',i) for i in inputs[6:])
    constants=b''.join(i.to_bytes(40,'little') for i in [0]+CONSTANTS)
    source=(scripts/'RowStages.sol.in').read_text()
    for name,data in [('PROGRAM',chain),('INPUTS',offsets),('CONSTANTS',constants)]:
        source=source.replace('@'+name+'@',data.hex())
    (root/'test/RowStages.sol').write_text(source)
    return blocks
