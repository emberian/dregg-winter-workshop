"""One-shot line check of the fixed public maps of two JSP2 proofs.

The ordinary verifier, typed input offsets and native transcripts stay
unchanged. Both claims are fixed before beta, the quotient before t.
See docs/notes/row-accumulation.md for scope and assumptions.
"""
from dataclasses import dataclass
from pathlib import Path
import struct
import subprocess

import row_program as ir
from row_word import mul


def digest(data):
    return bytes.fromhex(subprocess.check_output(
        ['cast','keccak','0x'+data.hex()],text=True).strip()[2:])


def encode(values):
    return b''.join(x.to_bytes(40,'little') for x in values)


def ancestors(outputs, inputs, ops, stop=()):
    used = set(outputs)
    boundary = set(stop)
    for i in reversed(range(len(ops))):
        v = inputs+i
        if v in used and v not in boundary:
            _,a,b = ops[i]
            used.update((a,b))
    return used


@dataclass
class Map:
    inputs: list
    ops: list
    maps: list
    outputs: list
    degree: int

    @classmethod
    def payment(cls):
        maps, outputs = ir.compile_bank(expose_maps=True)
        degrees = [0]*6+[1]*(len(ir.inputs)-6)
        for kind,a,b in ir.ops:
            if kind not in (0,1):
                raise ValueError("line check requires a polynomial program")
            degrees.append(degrees[a]+degrees[b] if kind else max(degrees[a],degrees[b]))
        return cls(ir.inputs,ir.ops,maps,outputs,max(degrees[i] for i in maps))

    def slice(self, outputs, stop=()):
        n = len(self.inputs)
        used = ancestors(outputs,n,self.ops,stop)
        return [(n+i,op,a,b) for i,(op,a,b) in enumerate(self.ops)
                if n+i in used and n+i not in stop]

    def evaluate_line(self, exe, left, right):
        # Reindex the public subgraph only. Neither child needs its witness.
        code = self.slice(self.maps)
        n = len(self.inputs)
        remap = {i:i for i in range(n)}
        data = bytearray(struct.pack('<4I', self.degree,n,len(code),len(self.maps)))
        for dst,op,a,b in code:
            data.extend(struct.pack('<3I',op,remap[a],remap[b]))
            remap[dst] = len(remap)
        for v in self.maps:
            data.extend(struct.pack('<I',remap[v]))
        raw = subprocess.check_output([exe],input=data+encode(left)+encode(right))
        assert len(raw)==(self.degree+1)*len(self.maps)*40
        return [int.from_bytes(raw[i:i+40],'little') for i in range(0,len(raw),40)]

    def compile_pair(self):
        # The second half of each bank continues to use its *own* coins.
        # Replay only the public subgraph at the interpolated point.
        n, m = len(self.inputs), len(self.maps)
        ir.inputs = list(range(2*n+2*m+self.degree-1+2))
        ir.ops,ir.memo = [],{}
        args = list(map(ir.Node,ir.inputs))
        ir.zero,ir.one=args[:2]
        left,right = args[:n],args[n:2*n]
        answers = args[2*n:2*n+2*m]
        quotient = args[2*n+2*m:-2]
        beta,t = args[-2:]
        def lerp(x,y):
            return x ^ t*(x^y)

        def run(regs, program):
            for dst,op,a,b in program:
                regs[dst] = regs[a]*regs[b] if op else regs[a]^regs[b]

        shared = self.slice(self.maps)
        tail = self.slice(self.outputs,self.maps)
        # Six verifier constants are identical at both endpoints.
        inputs = {v for _,_,a,b in shared for v in (a,b) if v<n}
        regs = {i:left[i] if i<6 else lerp(left[i],right[i]) for i in inputs}
        run(regs,shared)
        errors = [regs[v]^lerp(answers[i],answers[m+i]) for i,v in enumerate(self.maps)]
        error = horner(errors,beta)
        # Newton basis at the field elements 2..D would need extra constants.
        # Use the monomial quotient and multiply by the two-point vanishing polynomial.
        check = error ^ (t*(ir.one^t))*horner(quotient,t)
        result = [check]
        for source,values in [(left,answers[:m]),(right,answers[m:])]:
            child = dict(enumerate(source))
            child.update(zip(self.maps,values,strict=True))
            run(child,tail)
            result.extend(child[v] for v in self.outputs)
        return result


def horner(coeff,x):
    v = coeff[-1]
    for c in reversed(coeff[:-1]):
        v = c ^ v*x
    return v


def project(values,beta):
    v = values[-1]
    for a in reversed(values[:-1]):
        v = a ^ mul(v,beta)
    return v


def inverse(x):
    # Interpolation nodes and differences are all in the low GF64.
    assert 0 < x < 1<<64
    v = x
    for _ in range(62):
        v = mul(mul(v,v),x)
    return mul(v,v)


def interpolate(samples):
    # In characteristic two integer indices denote polynomial-basis
    # bit strings. Node differences are XOR, never integer subtraction.
    d = len(samples)
    inv = {j^i:None for i in range(d) for j in range(i)}
    for x in inv:
        inv[x] = inverse(x)
    coeff = samples.copy()
    for stride in range(1,d):
        for j in reversed(range(stride,d)):
            coeff[j] = mul(coeff[j]^coeff[j-1],inv[j^(j-stride)])
    for i in reversed(range(d-1)):
        for j in range(i,d-1):
            coeff[j] ^= mul(i,coeff[j+1])
    return coeff


def prove(model, exe, chain, children, forged=False):
    values = [ir.source_values(child,model.inputs) for child in children]
    samples = model.evaluate_line(exe,*values)
    m = len(model.maps)
    claims=samples[:2*m].copy()
    if forged:
        claims[0]^=1
    answers = encode(claims)
    prefixes = [(child/'row-statement.bin').read_bytes()[89:441]+
                (child/'row-proof.bin').read_bytes()[:23392] for child in children]
    root = digest(b'JSP2/line/v1'+chain+b''.join(map(digest,prefixes))+answers)
    beta = int.from_bytes(digest(b'\x00'+root), 'little')
    polynomial = interpolate([project(samples[i:i+m],beta) for i in range(0,len(samples),m)])
    # Subtract the affine interpolant of the endpoint answers. Only
    # coefficients 0 and 1 change, and division by X(X+1) is triangular.
    q = [0]*(model.degree-1)
    for i in reversed(range(2,len(polynomial))):
        q[i-2] = polynomial[i]
        polynomial[i-1] ^= q[i-2]
    assert polynomial[:2]==[project(samples[:m],beta),project(samples[:m],beta)^project(samples[m:2*m],beta)]
    return prefixes, answers+encode(q)


def compile_prover(directory,lib):
    exe = directory/'eval-line'
    deps = lib.parent if lib.parent.name=='deps' else lib.parent/'deps'
    subprocess.run(['rustc','--edition=2024','-O','-C','codegen-units=1','-L',f'dependency={deps}',
                    '--extern',f'dsig_binfield={lib}',Path(__file__).with_name('row_pair.rs'),'-o',exe],check=True)
    return exe


def compile_pair(scripts,root,model):
    outputs=model.compile_pair()
    chain,blocks=ir.program_blocks(outputs)
    offsets=b''.join(struct.pack('>H',i) for i in model.inputs[6:])
    constants=encode([0]+ir.CONSTANTS)
    source=(scripts/'RowStages.sol.in').read_text()
    start=source.index('    function prepare(')
    end=source.index('    function runPage(',start)
    source=source[:start]+(scripts/'RowPair.sol.in').read_text()+source[end:]
    for name,data in [('PROGRAM',chain),('INPUTS',offsets),('CONSTANTS',constants)]:
        source=source.replace('@'+name+'@',data.hex())
    size=2*len(model.maps)*40
    source=source.replace('@ANSWERS@',str(size)).replace('@ADVICE@',str(size+(model.degree-1)*40))
    (root/'test/RowStages.sol').write_text(source)
    return chain,blocks


def experiment(args):
    import json
    from tempfile import TemporaryDirectory
    from shutil import copy
    from row_quotient import EVM, SCHEDULES, code, make_hint
    from row_osaka import local_verifier, Relay, calldata, continuation
    scripts = Path(__file__).resolve().parent
    model = Map.payment()
    with TemporaryDirectory() as directory:
        root=Path(directory)
        test=root/'test'
        test.mkdir()
        (root/'src').mkdir()
        copy(EVM/'foundry.toml',root)
        copy(scripts/'RowContractions.sol.in',test/'RowContractions.sol')
        transcript=(scripts/'RowTranscript.sol.in').read_text()
        (test/'RowTranscript.sol').write_text(transcript.replace('@ROW_DRAWS@',str(SCHEDULES[args.profile])))
        (test/'RowQuotient.sol').write_text(code())
        chain,blocks=compile_pair(scripts,root,model)
        subprocess.run(['forge','build','--offline','--use','0.8.30','-j2','--silent'],cwd=root,check=True)
        exe=compile_prover(root,args.rlib.resolve())
        prefixes,advice=prove(model,exe,chain,args.fixtures)
        if prefixes[0]==prefixes[1]:
            raise ValueError('Choose two distinct public inputs')
        print('degree',model.degree,'map outputs',len(model.maps),'advice',len(advice),
              'products',sum(op for op,_,_ in ir.ops), 'pages',len(blocks),flush=True)
        with local_verifier(root,EVM,args.profile) as (rpc,send,target,arithmetic,deploy):
            def run(data,negative=False):
                relay=Relay(rpc,send,target)
                receipt=relay.advance(calldata('preparePair(bytes,bytes,bytes)',*prefixes,data))
                for i,block in enumerate(blocks):
                    state=continuation(receipt)
                    tx=calldata('step(bytes,bytes)',state,block)
                    if negative and i==len(blocks)-1:
                        relay.reject(tx)
                        return
                    receipt=relay.advance(tx)
                    print('page',i+1,relay.gas[-1],flush=True)
                assert len(receipt['logs'])==2
                for i,child in enumerate(args.fixtures):
                    def load(name):
                        return (child/f'row-{name}.bin').read_bytes()
                    pending=load('bind')
                    compact=pending[:1032]+b''.join(pending[i+8:i+48] for i in range(1032,len(pending)-2560,240))+pending[-2560:]
                    tree=load('tree')
                    hint=make_hint(tree,load('y'),load('claims'))
                    relay.finish(arithmetic,continuation(receipt,i),load('proof'),tree,load,compact,hint)
                print(json.dumps(dict(verified=2,settled=False,gas=relay.gas,calldata=relay.sizes,
                                      totalGas=sum(relay.gas),totalBytes=sum(relay.sizes),deployment=deploy)))
            run(advice)
            if args.negative:
                for i in (0,len(advice)-1):
                    run(advice[:i]+bytes([advice[i]^1])+advice[i+1:],True)
                    print('rejected changed byte',i)
                _,forgery=prove(model,exe,chain,args.fixtures,forged=True)
                run(forgery,True)
                print('rejected false claimed value with recomputed quotient')


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures',type=Path,nargs=2)
    parser.add_argument('--rlib',type=Path,required=True)
    parser.add_argument('--negative',action='store_true')
    parser.add_argument('--profile',choices=['Everyday80','Standard128'],default='Everyday80')
    experiment(parser.parse_args())
