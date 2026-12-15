"""Host control. Merge verifier-owned JSP2 polynomial claims in any binary tree.

This checks only the 23 public maps. Each leaf's statement, transcript replay,
bank, scalar and opening still need checking. The chain of merges must either
be replayed from authenticated leaves or proved. A digest alone cannot do so.
"""
import argparse
from dataclasses import dataclass, replace
from functools import cache
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

import row_accumulate as accum
import row_program as ir
from row_word import mul


def digest(tag, *parts):
    # Length-frame the binary preimage even for the variable-length IR.
    payload = b'Dregg/public-line/test/v1/' + tag + b'\0'
    payload += b''.join(struct.pack('<Q',len(p))+p for p in parts)
    return bytes.fromhex(subprocess.check_output(
        ['cast','keccak'],input=b'0x'+payload.hex().encode()).decode().strip()[2:])


def point(tag, *parts):
    return int.from_bytes(digest(tag,*parts),'little')


def lerp(a,b,t):
    return a ^ mul(a^b,t)


@dataclass(frozen=True)
class Claim:
    count: int
    history: bytes
    x: tuple
    b: int
    s: int

    def wire(self):
        return struct.pack('<Q',self.count)+self.history+accum.encode((*self.x,self.b,self.s))

    @classmethod
    def from_wire(cls,data,n):
        if len(data)!=40+40*(n+2):
            raise ValueError('wrong carry length')
        count = int.from_bytes(data[:8],'little')
        if not count:
            raise ValueError('empty carry')
        fields = [int.from_bytes(data[j:j+40],'little') for j in range(40,len(data),40)]
        return cls(count,data[8:40],tuple(fields[:-2]),*fields[-2:])


class PublicMap:
    def __init__(self, exe):
        self.exe = exe
        m = self.model = accum.Map.payment()
        n = len(m.inputs)
        self.shared = m.slice(m.maps)
        self.live = sorted({v for _,_,a,b in self.shared for v in (a,b) if 6 <= v < n})
        self.const = [0]+ir.CONSTANTS
        degrees = [0]*6 + [1]*(n-6)
        for kind,a,b in m.ops:
            degrees.append(degrees[a]+degrees[b] if kind else max(degrees[a],degrees[b]))
        self.order = sorted(range(len(m.maps)),key=lambda j:-degrees[m.maps[j]])
        self.degree = max(i+degrees[m.maps[j]] for i,j in enumerate(self.order))
        assert self.degree == m.degree <= 45
        code = b''.join(struct.pack('<4I',*op) for op in self.shared)
        self.key = digest(b'program',accum.encode(self.const),code,accum.encode(m.inputs),
                          accum.encode(m.maps),bytes(self.order))
        self.output_degrees = [degrees[v] for v in m.maps]

    def project(self,y,b):
        assert len(y)==len(self.order)
        return accum.project([y[i] for i in self.order],b)

    def full(self,x):
        assert len(x)==len(self.live)
        v = self.const + [0]*(len(self.model.inputs)-len(self.const))
        for i,t in zip(self.live,x,strict=True):
            v[i]=t
        return v

    def fixture(self,root):
        # The fixture exporter supplies the verifier's replayed challenge tape.
        # Here recompute and compare all 578 slots plus the send residual.
        ir.check(root,self.model.outputs)
        v = ir.source_values(root,self.model.inputs)
        assert v[:6]==self.const
        stmt,proof = [(root/f'row-{part}.bin').read_bytes() for part in ['statement','proof']]
        return digest(b'child',stmt,proof),tuple(v[i] for i in self.live)

    def check_tail(self, root, y):
        # Cut the program at the public maps. Consume the leaf's exact y,
        # with its own tape, opened product words and 571 sends.
        m = self.model
        regs = dict(enumerate(ir.source_values(root,m.inputs)))
        regs.update(zip(m.maps,y,strict=True))
        for v,k,l,r in m.slice(m.outputs,m.maps):
            regs[v] = mul(regs[l],regs[r]) if k else regs[l]^regs[r]
        residual,*bank = [regs[i] for i in m.outputs]
        sent = [x for j,x in enumerate(bank) if j not in (97,521,524,527,530,533,536)]
        proof = (root/'row-proof.bin').read_bytes()
        for b, offset in zip(sent,ir.sends(),strict=True):
            residual ^= mul(b,int.from_bytes(proof[offset:offset+40],'little'))
        expected = (root/'row-bind.bin').read_bytes()
        assert accum.encode([residual])==expected[984:1024]
        assert accum.encode(bank)==b''.join(expected[i:i+40] for i in range(1040,139752,240))

    def direct(self,x):
        v = self.full(x)
        return replace(self.model,degree=0).evaluate_line(self.exe,v,v)

    def leaf(self,origin,x,y):
        history = digest(b'leaf',self.key,origin,accum.encode(x),accum.encode(y))
        b = point(b'beta',history)
        return Claim(1,history,x,b,self.project(y,b))

    def prove(self,left,right):
        samples = self.model.evaluate_line(self.exe,self.full(left.x),self.full(right.x))
        m = len(self.order)
        projected = [self.project(samples[i*m:(i+1)*m],lerp(left.b,right.b,i))
                     for i in range(self.degree+1)]
        # Subtracting the affine interpolation of the alleged endpoints
        # only touches coefficients 0 and 1, hence leaves Q unchanged.
        poly = accum.interpolate(projected)
        q = [0]*(self.degree-1)
        for i in reversed(range(2,len(poly))):
            q[i-2] = poly[i]
            poly[i-1] ^= q[i-2]
        assert poly[:2]==[projected[0],projected[0]^projected[1]]
        return q

    def merge(self,left,right,q):
        if len(q)!=self.degree-1:
            raise ValueError('noncanonical quotient')
        history = digest(b'merge',self.key,left.wire(),right.wire(),accum.encode(q))
        t = point(b'line',history)
        s = lerp(left.s,right.s,t) ^ mul(mul(t,t^1),accum.project(q,t))
        return Claim(left.count+right.count,history,
                     tuple(lerp(a,b,t) for a,b in zip(left.x,right.x,strict=True)),
                     lerp(left.b,right.b,t),s)

    def decide(self,claim):
        return self.project(self.direct(claim.x),claim.b)==claim.s


def resume(exe):
    # Simulate a replacement relay with no path to earlier child files in
    # its arguments. It receives the two public states and a map evaluator.
    m = PublicMap(exe)
    width = 40+40*(len(m.live)+2)
    wire = sys.stdin.buffer.read()
    if len(wire)!=2*width:
        raise ValueError('wrong packet length')
    left,right = (Claim.from_wire(raw,len(m.live)) for raw in (wire[:width],wire[width:]))
    q = m.prove(left,right)
    sys.stdout.buffer.write(accum.encode(q)+m.merge(left,right,q).wire())


def cost(m):
    base = sum(k for _,k,_,_ in m.shared)
    leaf = len(m.order)-1
    merge = len(m.live)+2+(m.degree-2)+2
    print('per-child remaining products',sum(k for _,k,_,_ in m.model.slice(m.model.outputs,m.model.maps)),
          'plus send products',len(list(ir.sends())))
    print('n  direct_mul  merged_mul  leaf+quotient_B  F_samples')
    for n in [1,2,4,8,16,64]:
        print(n, n*base, n*leaf+(n-1)*merge+base+leaf,
              40*(n*(leaf+1)+(n-1)*(m.degree-1)),(n-1)*(m.degree+1))


def exercise(m,roots):
    print('degrees',m.output_degrees,'order',m.order)
    print('live inputs',len(m.live),'public products',sum(k for _,k,_,_ in m.shared))
    assert len(roots)>=2
    inputs = [m.fixture(root) for root in roots]
    answers = [m.direct(x) for _,x in inputs]
    for root,y in zip(roots,answers,strict=True):
        m.check_tail(root,y)
    print('each independently evaluated bank also matches after substituting leaf answers')
    leaves = [m.leaf(origin,x,y) for (origin,x),y in zip(inputs,answers,strict=True)]
    # Duplicate executions are algebra-only tests for fan-out, never duplicate effects.
    def combine(a,b):
        return m.merge(a,b,m.prove(a,b))
    a,b = leaves[:2]
    q = m.prove(a,b)
    pair = m.merge(a,b,q)
    assert m.decide(pair)
    print('pair passed, carry B',len(pair.wire()),'Q bytes',len(q)*40)
    try:
        m.merge(a,b,q+[0])
    except ValueError:
        pass
    else:
        raise AssertionError('accepted extra quotient term')
    assert not m.decide(m.merge(a,b,[q[0]^1,*q[1:]]))
    # An arbitrary reordered traversal is not the same history. The
    # quotient is symmetric only up to changing coordinates T -> T+1.
    assert m.merge(b,a,q).history != pair.history
    other = leaves[2] if len(leaves)>2 else b
    sample = pair.wire()+other.wire()
    response = subprocess.check_output([sys.executable,'-B',__file__,'--resume',m.exe],input=sample)
    q_size = 40*(m.degree-1)
    q3 = [int.from_bytes(response[i:i+40],'little') for i in range(0,q_size,40)]
    third = Claim.from_wire(response[q_size:],len(m.live))
    assert m.merge(pair,other,q3) == third
    # A receipt hash alone does not authenticate who made a leaf or what
    # the child verifier checked. The step must derive both inputs from
    # verifier-owned state. Reject a substituted previous handle.
    changed = replace(pair,history=bytes(32))
    assert m.merge(changed,other,q3)!=third
    print('verifier reproduced fresh process merge of two public carries')
    assert m.decide(third)
    balanced = combine(pair,combine(other,a))
    serial = combine(third,a)
    assert m.decide(balanced) and m.decide(serial)
    assert serial.history != balanced.history and serial.count==balanced.count==4
    # Mutate the highest-degree answer and recompute every quotient,
    # including a subsequent merge of two already folded claims.
    wrong = answers[0].copy()
    wrong[m.order[0]] ^= 1
    false = m.leaf(*inputs[0],wrong)
    assert not m.decide(false)
    bad_pair = combine(false,b)
    assert not m.decide(bad_pair)
    bad_end = combine(bad_pair,pair)
    assert not m.decide(bad_end)
    print('serial and balanced passed; false answer, false carry, altered and long Q refused')
    cost(m)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('fixtures',nargs='*',type=Path)
    p.add_argument('--rlib',type=Path)
    p.add_argument('--resume',type=Path,help=argparse.SUPPRESS)
    args = p.parse_args()
    if not __debug__:
        p.error('enable assertions')
    # All interpolation nodes are fixed. Cache only public field inverses.
    accum.inverse = cache(accum.inverse)
    if args.resume:
        resume(args.resume)
        return
    if not args.rlib or len(args.fixtures)<2:
        p.error('supply --rlib and at least two fixture directories')
    with TemporaryDirectory() as tmp:
        exercise(PublicMap(accum.compile_prover(Path(tmp),args.rlib.resolve())),args.fixtures)


if __name__=='__main__':
    main()
