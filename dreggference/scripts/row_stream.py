"""Local zero-authority Osaka replay stream of public JSP2 verifier claims.

Append only needs the previous public carry and the next proof. The final
scalar decision uses the six-layer intra-proof reduction at a virtual point.
Each native tail is released for independent replay after this decision.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import struct

import row_accumulate as old
import row_layer_check as checks
from row_layers import Layers, init, encode, digest, horner, HERE, ir
from row_osaka import Relay, calldata, continuation, local_verifier
from row_public_fold import Claim, PublicMap, lerp
from row_quotient import make_hint, EVM


def append_program(f):
    model=f.model
    n=len(model.inputs)
    assert len(f.live)==289 and len(model.maps)==23 and 2<=f.degree<=45
    args=init(n+23+1+291+f.degree)
    y=args[n:n+23]
    b=args[n+23]
    prior=args[n+24:n+24+291]
    q,t=args[-f.degree:-1],args[-1]
    right=[args[i] for i in f.live]+[b,horner([y[i] for i in f.order],b)]
    merged=[v^t*(v^w) for v,w in zip(prior,right,strict=True)]
    merged[-1] ^= t*(ir.one^t)*horner(q,t)
    regs=dict(enumerate(args[:n]))
    regs.update(zip(model.maps,y,strict=True))
    for v,k,i,j in model.slice(model.outputs,model.maps):
        regs[v]=regs[i]*regs[j] if k else regs[i]^regs[j]
    return merged+[regs[i] for i in model.outputs]


class Stream:
    @classmethod
    def browser(cls,layer_exe,pair_exe):
        stream=cls.__new__(cls)
        stream.layers=Layers.new()
        stream.exe=layer_exe
        stream.f=PublicMap(pair_exe)
        return stream

    def __init__(self,root,lib):
        self.layers=Layers.new()
        self.exe=checks.compile_prover(root,lib)
        self.f=PublicMap(old.compile_prover(root,lib))

    def emit(self,root):
        f = self.f
        self.append_key,(self.page,)=ir.program_blocks(append_program(f))
        assert sum(k for k,_,_ in ir.ops)==1204+f.degree
        self.solo_key,self.solo_pages=ir.program_blocks(self.layers.compile())
        out=self.layers.compile(f.order)
        self.chain,blocks=ir.program_blocks(out)
        source=(HERE/'RowStages.sol.in').read_text()
        start=source.index('    function prepare(')
        end=source.index('    function runPage(',start)
        both=(HERE/'RowStream.sol.in').read_text().replace('@QSIZE@',str((f.degree-1)*40))
        solo=(HERE/'RowLayers.sol.in').read_text().replace('program','soloProgram')
        solo=solo.replace('function complete(', 'function completeSolo(').replace('@ADVICE@','4840')
        source=source[:start]+both.replace('@SOLO_PREPARE@',solo)+source[end:]
        offsets=b''.join(struct.pack('>H',i) for i in f.model.inputs[6:])
        scatter=b''.join(struct.pack('>H',40*i) for i in f.live)
        for key,value in [('PROGRAM',self.chain),('SOLO',self.solo_key),('APPEND',self.append_key),('INPUTS',offsets),
                          ('SCATTER',scatter),('CONSTANTS',encode(f.const)),
                          ('FIXED',encode(self.layers.constants))]:
            source=source.replace('@'+key+'@',value.hex())
        source=source.replace('@DOMAIN@','JSP2/KeccakLayers/v1')
        (root/'test/RowStages.sol').write_text(source)
        return self.chain,blocks

    def advice(self,prev,child,wrong=False):
        prefix=(child/'row-statement.bin').read_bytes()[89:441]+(child/'row-proof.bin').read_bytes()[:23392]
        f=self.f
        tape=ir.source_values(child,f.model.inputs)
        x=tuple(tape[i] for i in f.live)
        y=f.direct(x)
        if wrong:
            y[0] ^= 1
        origin=digest(b'Dregg/stream/leaf/v1'+self.chain+self.append_key+digest(prefix)+encode(y))
        b=int.from_bytes(digest(bytes(1)+origin),'little')
        leaf=Claim(1,origin,x,b,f.project(y,b))
        if not prev:
            q=[]
        else:
            # The EVM continuation encodes the count in network byte order.
            prior=Claim.from_wire(prev[:8][::-1]+prev[8:],len(x))
            q=f.prove(prior,leaf)
        h=digest(b'Dregg/stream/link/v1'+digest(prev)+origin+encode(q))
        t=int.from_bytes(digest(bytes([1])+h),'little')
        if prev:
            x=tuple(lerp(a,d,t) for a,d in zip(prior.x,leaf.x,strict=True))
            b=lerp(prior.b,leaf.b,t)
            s=lerp(prior.s,leaf.s,t)^old.mul(old.mul(t,t^1),old.project(q,t))
            want=Claim(prior.count+1,h,x,b,s)
        else:
            want=Claim(1,h,x,b,leaf.s)
        return prefix,encode(y),encode(q),want

    def append(self,relay,prev,child,wrong=False):
        prefix,y,q,want=self.advice(prev,child,wrong)
        fn='append(bytes,bytes,bytes,bytes,bytes)'
        if prev:
            changed=prev[:-1]+bytes([prev[-1]^1])
            relay.reject(calldata(fn,changed,prefix,y,q,self.page))
        tx=calldata(fn,prev,prefix,y,q,self.page)
        receipt=relay.advance(tx)
        raw=bytes.fromhex(receipt['logs'][-1]['data'][2:])
        def field(pos):
            i=int.from_bytes(raw[pos:pos+32],'big')
            return raw[i+32:i+32+int.from_bytes(raw[i:i+32],'big')]
        carry,tail=field(0),field(32)
        assert carry==want.wire()[:8][::-1]+want.wire()[8:]
        assert len(carry)==11680 and len(tail)==1080+23160
        relay.reject(calldata('release(bytes32,bytes)',tail,fixed=digest(carry)))
        print('append',want.count,'gas',relay.gas[-1],flush=True)
        return carry,tail

    def decide(self,relay,carry,blocks,negative):
        f=self.f
        x=Claim.from_wire(carry[:8][::-1]+carry[8:],len(f.live))
        assert f.decide(x) != negative
        _,adv,_,_=self.layers.on_point(self.exe,self.chain,carry,f.full(x.x))
        data=calldata('decide(bytes,bytes,bytes)',carry,blocks[0],adv)
        for i in range(len(blocks)):
            if i==len(blocks)-1 and negative:
                try:
                    relay.rpc('eth_call',dict(to=relay.target,data='0x'+data.hex()),'latest')
                except ValueError as err:
                    if 'stream decision' in str(err):
                        return
                    raise
                raise AssertionError('accepted false folded history')
            receipt=relay.advance(data)
            if i+1<len(blocks):
                data=calldata('step(bytes,bytes)',continuation(receipt),blocks[i+1])
            else:
                assert bytes.fromhex(receipt['logs'][-1]['data'][2:])==digest(carry)


def experiment(root,lib,children,negative):
    stream=Stream(root,lib)
    work=root/'evm'
    for p in children:
        assert (p/'row-proof.bin').read_bytes()[:8] == b'JSPER42\0'
    _,blocks=checks.build(work,'Everyday80',stream)
    with local_verifier(work,EVM,'Everyday80') as (rpc,send,target,arithmetic,setup):
        def run(forged):
            relay=Relay(rpc,send,target)
            carry=b''
            tails=[]
            for i,child in enumerate(children):
                carry,tail=stream.append(relay,carry,child,wrong=forged and i==0)
                tails.append((digest(carry),tail,child))
            stream.decide(relay,carry,blocks,forged)
            if forged:
                print('rejected false first leaf after recomputing all later advice',flush=True)
                return
            boundary=len(relay.gas)
            for key,tail,child in reversed(tails):
                def load(name):
                    return (child/f'row-{name}.bin').read_bytes()
                release=calldata('release(bytes32,bytes)',tail,fixed=key)
                relay.reject(calldata('release(bytes32,bytes)',tail[:-1]+bytes([tail[-1]^1]),fixed=key))
                state=continuation(relay.advance(release))
                assert state==tail
                relay.reject(release)
                pending=load('bind')
                slots=b''.join(pending[i+8:i+48] for i in range(1032,len(pending)-2560,240))
                compact=pending[:1032]+slots+pending[-2560:]
                tree=load('tree')
                hint=make_hint(tree,load('y'),load('claims'))
                relay.finish(arithmetic,state,load('proof'),tree,load,compact,hint)
            print(json.dumps(dict(verified=len(children),settled=False,gas=relay.gas,calldata=relay.sizes,
                                  totalGas=sum(relay.gas),totalBytes=sum(relay.sizes),deployment=setup,
                                  throughDecision=sum(relay.gas[:boundary]))),flush=True)
        run(False)
        if negative:
            run(True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures',type=Path,nargs='+')
    parser.add_argument('--rlib',type=Path,required=True)
    parser.add_argument('--negative',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    with TemporaryDirectory() as tmp:
        experiment(Path(tmp),args.rlib.resolve(),args.fixtures,args.negative)
