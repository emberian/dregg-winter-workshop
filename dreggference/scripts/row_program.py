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
    reg=[zero]*784
    reg[6:8]=[ch[30],one]
    for off, point in [(8,r[:6]),(72,rho[:6]),(136,r[6:12]),(200,r[12:]),
                       (264,rho[12:]),(392,r[6:9]),(400,rho[6:9]),(408,r[9:12]),
                       (416,rho[9:12]),(424,r[:3]),(432,rho[:3]),(440,r[3:6]),(448,rho[3:6])]:
        reg[off:off+(1<<len(point))]=eq(point)
    program=iter(i for i, in struct.iter_unpack('<H',PLAN.read_bytes()))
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
    bit=eq(wire[:6])
    weights=eq(wire[6:])
    target=total(weights[i]*total(w.op(2+j,v) for j,v in enumerate(bit)) for i,w in enumerate(public))
    return gate,reg[1],reg[2],wiring,target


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
            w=eq(j[6:])
            beta=ch[89+20*layer]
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
            weights.append(total(projected[i]*((w[i]^columns[(i+4)%5])*rot[t]^
                                  columns[(i+1)%5]*rot[(t+1)%64]) for i,t in enumerate(RHO)))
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
        # Share identical low-address runs across ports and checkpoint groups.
        runs={}
        def gather(addresses):
            groups={}
            for i,a in enumerate(addresses):
                groups.setdefault(a>>5,[]).append((i,a&31))
            result=zero
            for h,pairs in groups.items():
                key=tuple(pairs)
                if key not in runs:
                    runs[key]=total(lane[i]*low[l] for i,l in pairs)
                result ^= high[h]*runs[key]
            return result
        for seg in range(4):
            w=zero
            for i in range(42 if seg<2 else 48):
                state=seg+int(not is_input)-(2 if i>=42 else 0)
                w ^= port[i]*gather(ports[i][state])
            weight=weight*beta^bits*w
    return weight,pad


def transfer(z,r):
    # Enumerate the 64 aligned pieces of the fixed 6176-word layout.
    def piece(logical,physical,free):
        n=6+free
        def choose(point,index):
            return prod(x if index>>i&1 else one^x for i,x in enumerate(point[n:]))
        return match(z[:n],r[:n])*choose(z,logical>>free)*choose(r,physical>>free)
    v=piece(2048,12160,7)^piece(6144,11840,5)
    for i in range(16):
        v ^= piece(4096+128*i,3968+256*i,7)^piece(128*i,8064+256*i,7)
    for i in range(30):
        v ^= piece(2176+64*i,4160+256*i,6)
    return v


def sends():
    for off,count in [(32,57),(2320,39),(3888,1),(3928,1),(4032,40),
                      (5672,342),(19384,39)]:
        yield from range(off,off+count*40,40)
    for i in range(6):
        yield 20952+40*i
        yield 21192+40*i
    yield from range(21744,23344,40)


def compile_bank():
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
    public=[take(S+89+8*i) for i in range(44)]
    opened=[take(P+3968)]+[take(P+21432+40*i) for i in range(6)]
    value=take(P+23344)
    gate,const,inner,wiring,target=word()
    weights,shifts=keccak()
    link,pad=pointer()
    power=[one]
    for _ in range(26):
        power.append(power[-1]*ch[263])
    batch=power[26]*prod(ch[243:263])
    gamma=ch[242]
    ptr=power[13]
    for x in ch[222:241]:
        ptr *= inv3*x*(x^two)
    beta=ch[221]
    bottom=power[12]*weights[6]^ptr*total(prod([beta]*j) for j in range(4,8))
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
    residual=const*power[1]*prod(ch[31:50])^target*power[4]^pad*ptr
    residual ^= power[2]*opened[0]
    for i in range(6):
        residual ^= power[14+2*i]*(opened[1+i]^ch[241])
        residual ^= shifts[i]*power[6+i]*prod(ch[98+20*i:109+20*i])
    a,b,c=[transfer(ch[j:j+19],ch[243:263]) for j in (31,59,222)]
    residual ^= power[26]*value*(a^gamma*(b^gamma*c))
    # RowPage.rowResidual handles the final dot from the proof prefix.
    return [residual]+slots


def pages(outputs):
    # Project the register file onto exactly the live values at each boundary.
    count=len(inputs)
    last=[-1]*(count+len(ops))
    for i,(_,a,b) in enumerate(ops):
        last[a]=last[b]=i
    for v in outputs: last[v]=len(ops)
    live=list(range(count))
    start=0
    while start<len(ops):
        stop=start
        cost=0
        # Leave room under Osaka for live registers, logs and memory growth.
        # Measured peak on the 77,072-byte control is 14.20M including those.
        while stop<len(ops) and cost<8_300_000:
            cost+=10000 if ops[stop][0]==1 else 400
            stop+=1
        after=outputs if stop==len(ops) else [
            v for v in live+list(range(count+start,count+stop)) if last[v]>=stop]
        loc={v:i for i,v in enumerate(live)}
        data=bytearray(struct.pack('>HHH',len(live),stop-start,len(after)))
        for i in range(start,stop):
            k,a,b=ops[i]
            data.extend(struct.pack('>BHH',k,loc[a],loc[b]))
            loc[count+i]=len(live)+i-start
        for v in after:
            data.extend(struct.pack('>H',loc[v]))
        assert len(after)<=2800 and len(data)+40*len(live)<115000
        yield bytes(data)
        live,start=after,stop


def check(root,outputs):
    read=lambda n:(root/f'row-{n}.bin').read_bytes()
    pending=read('bind')
    src=tape(read('trace'),pending)+read('proof')[:23392]+read('statement')
    values=[([0]+CONSTANTS)[65535-i] if i>65000 else int.from_bytes(src[i:i+40],'little') for i in inputs]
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


def compile_stages(scripts,root):
    import subprocess
    outputs=compile_bank()
    chain=bytes(32)
    blocks=[]
    for page in reversed(list(pages(outputs))):
        block=chain+page
        blocks.append(block)
        chain=bytes.fromhex(subprocess.check_output(['cast','keccak','0x'+block.hex()],text=True).strip()[2:])
    offsets=b''.join(struct.pack('>H',i) for i in inputs[6:])
    constants=b''.join(i.to_bytes(40,'little') for i in [0]+CONSTANTS)
    source=(scripts/'RowStages.sol.in').read_text()
    for name,data in [('PROGRAM',chain),('INPUTS',offsets),('CONSTANTS',constants)]:
        source=source.replace('@'+name+'@',data.hex())
    (root/'test/RowStages.sol').write_text(source)
    return blocks[::-1]
