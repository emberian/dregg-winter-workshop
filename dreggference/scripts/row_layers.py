"""One curve check for the six repeated Keccak wiring maps of a JSP2 proof.

Opt-in local experiments. Native challenges and public statements remain unchanged.
The relay and EVM verifier derive the inputs from the same public prefix.
"""
from dataclasses import dataclass
from functools import reduce
from operator import xor
from pathlib import Path
import struct
import subprocess

import row_program as ir
from row_accumulate import Map, digest, encode, horner, inverse
from row_word import mul

HERE = Path(__file__).resolve().parent
MASK_BITS = (0,1,3,7,15,31,63)
SPECIAL = (0,1,4,6,9,11,14,16,19,21,24)
N = 6
ARITY = 30
DOMAIN = b'JSP2/KeccakLayers/v1'


def init(n):
    ir.inputs = list(range(n))
    ir.ops,ir.memo = [],{}
    args = list(map(ir.Node,ir.inputs))
    ir.zero,ir.one = args[:2]
    return args


def shared(args):
    j,u,beta = args[:11],args[11:22],args[22]
    w,projected = ir.keccak_layer(j,u,beta)
    # Keccak iota contributes at only seven positions in a binary lane.
    # The selector-dependent weights occupy seven separate coordinates.
    bits = ir.eq(j[:6])
    shift = ir.zero
    for i in SPECIAL:
        t = ir.RHO[i]+int(i%5==4)
        shift ^= projected[i]*ir.total(data*bits[(k+t)%64]
                                      for data,k in zip(args[23:],MASK_BITS,strict=True))
    return w,shift


def coordinates(ch,zero,one,multiply):
    out = []
    for i in range(1,7):
        j = 78+20*i
        u = 210 if i==6 else j+20
        values = list(ch[j:j+11])+list(ch[u:u+11])+[ch[j+11]]
        if i==6:
            values += [zero]*7
        else:
            a,b = ch[j-2:j]
            cross = multiply(a,b)
            selector = (one^a^b^cross,a^cross,b^cross,cross)
            for bit in MASK_BITS:
                values.append(reduce(xor,(v for k,v in enumerate(selector)
                                          if ir.RC[6*k+5-i]>>bit & 1),zero))
        assert len(values)==ARITY
        out.append(values)
    return out


def specification(n=N):
    x = init(2+ARITY)
    outputs = shared(x[2:])
    deg = [0,0]+[1]*ARITY
    for kind,l,r in ir.ops:
        deg.append(deg[l]+deg[r] if kind else max(deg[l],deg[r]))
    degrees = [deg[j] for j in outputs]
    bound = max(degrees)*(n-1)
    # An executed straight-line program and its two output registers.
    code = struct.pack('<4I',n,ARITY,bound,len(ir.ops))
    code += b''.join(struct.pack('<3I',*op) for op in ir.ops)
    return code+struct.pack('<2I',*outputs),degrees,bound


def lagrange(t,constants,n):
    # Adjacent denominators coincide over a binary field for even n.
    # Supply all distinct nontrivial constants from the pinned program.
    def constant(c):
        if c==0: return ir.zero
        if c==1: return ir.one
        if c not in constants:
            raise ValueError(c)
        return constants[c]
    diffs = [t^constant(i) for i in range(n)]
    basis = []
    for i in range(n):
        v = ir.prod(d for j,d in enumerate(diffs) if i!=j)
        basis.append(v*constant(denominator(i,n)))
    return basis, ir.prod(diffs)


def denominator(i,n):
    den = reduce(mul,(i^j for j in range(n) if i!=j),1)
    return inverse(den)


def blend(values,basis):
    # Use sum L_i = 1. The verifier never divides by a challenge.
    return values[0]^ir.total(w*(v^values[0]) for v,w in zip(values[1:],basis[1:],strict=True))


@dataclass
class Layers:
    model: Map
    code: bytes
    degrees: list
    qlen: int
    constants: list

    @classmethod
    def new(cls):
        model=Map.payment()
        code,deg,d = specification()
        nums = list(dict.fromkeys([*range(2,N)]+[denominator(i,N) for i in range(N)]))
        return cls(model,code,deg,d+1-N,nums)

    def compile(self,decision_order=None):
        m = self.model
        count=len(m.inputs)
        nconst=len(self.constants)
        args=init(count+nconst+11+self.qlen+2+(2 if decision_order else 0))
        if decision_order:
            b,supplied=args[-2:]
            args=args[:-2]
        constants=dict(zip(self.constants,args[count:count+nconst],strict=True))
        claims=args[count+nconst:count+nconst+11]
        q=args[-self.qlen-2:-2]
        beta,t = args[-2:]
        coords = coordinates(args[6:270],ir.zero,ir.one,lambda a,b:a*b)
        basis,vanishing = lagrange(t,constants,N)
        values = [blend(group,basis) for group in zip(*coords,strict=True)]
        w,s = shared(values)
        dw = w^blend(claims[::2],basis)
        ds = s^blend(claims[1::2]+[ir.zero],basis)
        check = dw ^ beta*ds ^ vanishing*horner(q,t)
        # Only the six inner/bottom weights and five nontrivial shifts
        # are replaced. Layer zero and the remainder use ordinary equations.
        keys = [k for i in range(6) for k in (m.maps[6+i],m.maps[13+i] if i<5 else None) if k is not None]
        regs = dict(enumerate(args[:count]))
        regs.update(zip(keys,claims,strict=True))
        targets=m.maps if decision_order else m.outputs
        for v,op,left,right in m.slice(targets,keys):
            regs[v]=regs[left]*regs[right] if op else regs[left]^regs[right]
        if decision_order:
            return [check,horner([regs[m.maps[i]] for i in decision_order],b)^supplied]
        return [check]+[regs[v] for v in m.outputs]

    def prove(self,exe,chain,child,forged=False):
        def load(name):
            return (child/f'row-{name}.bin').read_bytes()
        prefix = load('statement')[89:441]+load('proof')[:23392]
        tape = ir.source_values(child,self.model.inputs)
        return self.on_point(exe,chain,prefix,tape,forged)

    def on_point(self,exe,chain,prefix,tape,forged=False):
        args = coordinates(tape[6:270],0,1,mul)
        base = self.code+encode([x for row in args for x in row])
        def get(payload):
            raw=subprocess.check_output([exe],input=base+payload)
            return struct.unpack_from('<Q',raw)[0],raw[8:]
        ns,answers=get(b'')
        assert len(answers)==12*40 and answers[-40:]==bytes(40)
        if forged:
            answers=bytes([answers[0]^1])+answers[1:]
        claims=answers[:-40]
        seed=digest(DOMAIN+chain+digest(prefix)+claims)
        beta=digest(bytes(1)+seed)+bytes(8)
        extra,q=get(beta+answers)
        assert len(q)==self.qlen*40
        return prefix,claims+q,ns,extra

    def emit(self,root):
        out=self.compile()
        chain,blocks=ir.program_blocks(out)
        source=(HERE/'RowStages.sol.in').read_text()
        body=(HERE/'RowLayers.sol.in').read_text()
        a=source.index('    function prepare(')
        b=source.index('    function step(',a)
        source=source[:a]+body+source[b:]
        offsets=b''.join(struct.pack('>H',i) for i in self.model.inputs[6:])
        for name,value in [('PROGRAM',chain.hex()),('INPUTS',offsets.hex()),
                           ('CONSTANTS',encode([0]+ir.CONSTANTS).hex()),
                           ('FIXED',encode(self.constants).hex()),('DOMAIN',DOMAIN.decode()),
                           ('ADVICE',str(40*(11+self.qlen)))]:
            source=source.replace('@'+name+'@',value)
        (root/'test/RowStages.sol').write_text(source)
        return chain,blocks
