"""Emit WHIR in isolation and replay unchanged Rust fixtures on local Osaka.

Requires warm Lean imports, Anvil and cast. Never modifies repository artifacts.
Use --repeat N --report-json PATH to retain paired receipt measurements.
The default rejects gas regressions. --min-saved-gas sets a per-pair floor.
"""
import argparse
import json
import os
from statistics import median
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from cost_host import ART, FIX, Local, blob, local_osaka, sig, word

LEAN = ART.parents[1] / 'lean'
SOURCE = LEAN / 'Dreggference/Evm/WhirKeccakVerifier.lean'
P = (1 << 61) - (1 << 54) + 1
EMIT = r"""
open Dreggference.Evm Dreggference.Evm.WhirKeccak Dreggference.Evm.EvmDsl

-- Standalone kernels exercise boundary values that never occur in the
-- actual random opening vectors. Use only test inputs of the stated sizes.
def probe : EvmProg := {
  fns := #[preparedProduct 0, preparedProduct 1, preparedProduct 2, fLoadLeaf, fLoadExt]
  main := ifThenElse (eEq eCalldataSize (c 640)) (seqList [
    calldataCopy (c RALL) (c 0) (c 480),
    calldataCopy (c T1) (c 480) (c 160),
    sv vRPTR (c RALL), sv vK (c 3), prepareFold,
    seqList ((List.range 3).map fun level => seqList [
      xCopy (c EB) (c T1), .callFn level,
      xCopy (c (FB+160*level)) (c EC)]),
    c 480, c FB, .halt .returnOp]) (seqList [
    sv vSRC (c 0), sv vDST (c FB), sv vLBV (c 32),
    ifThenElse (eEq eCalldataSize (c 32))
      (seqList [.callFn 3, c 128, c FB, .halt .returnOp])
      (seqList [.callFn 4, c 160, c FB, .halt .returnOp])])
}

def probeShift : EvmProg := {
  fns := whirKeccakProg.fns.extract 0 15
  main := seqList [
    -- A single table covers the 3,2,3 shift blocks of n16_qrom128.
    st RT (c 4), st (RT+256) (c 3), st (RT+512) (c 2), st (RT+768) (c 3),
    sv vNR (c 4), sv vRN (c 12),
    calldataCopy (c RALL) (c 0) (c 1920), shiftBlocks,
    sv vY (eCalldataLoad (c 1920)), sv vE (eCalldataLoad (c 1952)),
    xOne (c ACC), applyShiftBlocks, st (ACC+160) (gv vY),
    c 192, c ACC, .halt .returnOp]
}

def main (args : List String) : IO Unit := do
  for (name,prog) in [("WhirKeccakVerifier",whirKeccakProg),
                       ("WhirKeccakVerifierWide",whirKeccakWideProg),("probe",probe),("shift",probeShift)] do
    let code ← match prog.compile with
      | .ok code => pure code
      | .error e => throw (IO.userError e)
    let .ok init := wrapCreationBytecode code | throw (IO.userError "init failed")
    IO.FS.writeBinFile (args.head!++"/"++name++".init.bin") init
    IO.println s!"{name} bytes {code.size}, stack {progMaxStackDepth prog}"
"""


def emit(root):
    path = root / 'WhirProbe.lean'
    path.write_text(SOURCE.read_text() + EMIT)
    subprocess.run(['lake','env','lean','-j2','-s65536','--run',str(path),str(root)],
                   check=True, cwd=LEAN, env=dict(os.environ,LEAN_NUM_THREADS='2',DSIG_THREADS='2'))


def words(values):
    return b''.join(map(word,values))


def product(a,b):
    coeff = [0]*9
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            coeff[i+j] += x*y
    for i in reversed(range(5,9)):
        coeff[i-5] += 5*coeff[i]
        coeff[i-4] += coeff[i]
    return words(c%P for c in coeff[:5])


def kernels(c,target):
    rng = Random(714)
    basis = [[int(i==j) for j in range(5)] for i in range(5)]
    high = [P-1]*5
    for x in [*basis,high]+[[rng.randrange(P) for _ in range(5)] for _ in range(12)]:
        for y in [*basis,high,[rng.randrange(P) for _ in range(5)]]:
            z = [x,x[::-1],x[2:]+x[:2]]
            data = b''.join(map(words,z))+words(y)
            assert c.read(target,data) == b''.join(product(v,y) for v in z)
    for width in [4,5]:
        for i in range(width):
            for value in (0,1,P-1,P,P+1,1<<63,(1<<64)-1):
                limbs = [P-1]*width
                limbs[i] = value
                data = b''.join(t.to_bytes(8,'big') for t in limbs)
                if value<P:
                    assert c.read(target,data)==words(limbs)
                else:
                    c.reject(target,data)
    print('Matched 378 matrix products and 63 boundary loads')


def shifts(c,target):
    rng = Random(715)
    for _ in range(4):
        rows = [[rng.randrange(P) for _ in range(5)] for _ in range(12)]
        for y in (0,1,P-1,rng.randrange(P)):
            for start in (4,7,9,12):
                value = [1,0,0,0,0]
                x = y
                for r in rows[start:]:
                    factor = [((1-x)*int(i==0) + (2*x-1)*a) % P
                              for i,a in enumerate(r)]
                    raw = product(value,factor)
                    value = [int.from_bytes(raw[i:i+32],'big') for i in range(0,len(raw),32)]
                    x = x*x % P
                data = words(v for r in rows for v in r)+words([y,start])
                assert c.read(target,data)==words(value+[x])
    print('Matched 64 blocked products and advanced powers against direct evaluation')


def fixture(name):
    return [(FIX/f'whir/{name}.{kind}.bin').read_bytes() for kind in ('meta','proof')]


def gas_summary(name, samples, floor=0):
    savings = [old-new for old,new in samples]
    if not savings or min(savings) < floor:
        raise AssertionError((name, floor, samples))
    return dict(profile=name, gas=samples, medianSaved=median(savings),
                minSaved=min(savings), maxSaved=max(savings), requiredSaved=floor)


def check(c,targets,name,repeats=1,floor=0):
    meta,proof = fixture(name)
    params = [int.from_bytes(meta[i:i+32],'big') for i in range(128,len(meta),32)]
    assert params[2]==len(proof)
    n = params[0]
    zk = params[18]!=0
    first = 68 if zk else 36
    claims = int.from_bytes(proof[first-4:first],'big')
    expected = c.hash(proof[:first+claims*(n+1)*40])
    call = sig('verifyReceipt(bytes32,bytes32,bytes)')
    opening = sig('verifyWhirOpening(bytes32,bytes32,bytes)')
    hdr = meta[:64]+word(96)
    data = call+hdr+blob(proof)
    for addr in targets:
        assert c.read(addr,data)==word(1)
        assert c.read(addr,opening+data[4:])==expected
    samples = [[int(c.send(None,addr,data)['gasUsed'],16) for addr in targets]
               for _ in range(repeats)]
    gas = samples[0]
    result = gas_summary(name, samples, floor)
    rejects = [data[:4]+bytes([data[4]^1])+data[5:],data[:36]+bytes([data[36]^1])+data[37:],
               call+hdr+blob(proof[:-1]),call+hdr+blob(proof+b'\0')]
    indices = [31,len(proof)//2]+[params[i]+7 for i in (4,6,7,8,9,10,11,12)]
    if params[5]!=params[6]:
        indices.append(params[5]+7)
    if zk:
        indices += [63]+[params[i]+7 for i in (18,19,20)]
    for i in indices:
        rejects.append(call+hdr+blob(proof[:i]+bytes([proof[i]^1])+proof[i+1:]))
    for other in rejects:
        c.reject(targets[1],other)
    print(f'{name:27} {len(proof):7} {len(data):7} {gas[0]:10} {gas[1]:10} '
          f'{gas[0]-gas[1]:9} {100*(1-gas[1]/gas[0]):6.2f}% {len(rejects):4}',flush=True)
    return result


def deploy(c,root,name):
    code = (root/f'{name}.init.bin').read_bytes()
    r = c.send(None,None,code)
    address = r['contractAddress']
    assert c.rpc('eth_getCode',address,'latest')=='0x'+code[11:].hex()
    return address


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report-json', type=Path)
    parser.add_argument('--repeat', type=int, default=1)
    parser.add_argument('--min-saved-gas', type=int, default=0)
    args = parser.parse_args()
    if args.repeat < 1 or args.min_saved_gas < 0:
        parser.error("positive repeat count and nonnegative gas floor required")
    results = []
    with TemporaryDirectory() as tmp:
        root=Path(tmp)
        emit(root)
        with local_osaka() as rpc:
            c=Local(rpc)
            kernels(c,deploy(c,root,'probe'))
            shifts(c,deploy(c,root,'shift'))
            print('profile                     proof B call B   baseline    changed   savings    pct refused')
            for contract,profiles in [
                ('WhirKeccakVerifier', ['n16_johnson106','n16_johnson128','n16_johnson106_zk',
                                        'n16_johnson128_zk','n16_johnson106_zk_vault']),
                ('WhirKeccakVerifierWide',['n16_qrom128','n16_unique80','n20_johnson106','n20_johnson128'])]:
                targets=[deploy(c,p,contract) for p in (ART,root)]
                for name in profiles:
                    results.append(check(c,targets,name,args.repeat,args.min_saved_gas))
    if args.report_json:
        args.report_json.write_text(json.dumps(results, indent=2)+'\n')


if __name__=='__main__':
    main()
