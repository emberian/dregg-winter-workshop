"""Measure and cross-check PikkuFold on fresh local Osaka Anvil. No artifact writes."""
import argparse
import os
from pathlib import Path
import subprocess
import shutil
from tempfile import TemporaryDirectory

from cost_host import ART, HERE, Local, blob, bridge, local_osaka, sig, word

LEAN = HERE.parent/'lean'
SOURCE = LEAN/'Dreggference/Evm/PikkuFoldVerifier.lean'
MAIN = """
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let program := pikkuFoldVerifierProg
  let code ← match program.compile with
    | .ok code => pure code
    | .error message => throw (IO.userError message)
  let .ok init := wrapCreationBytecode code | throw (IO.userError "init rejected")
  IO.FS.writeBinFile args.head! init
"""


def emit(root, source, name, program="pikkuFoldVerifierProg"):
    src = root/(name+'.lean')
    out = root/(name+'.bin')
    src.write_text(source+MAIN.replace("pikkuFoldVerifierProg",program))
    subprocess.run(['lake','env','lean','-j2','-s65536','--run',str(src),str(out)],
                   cwd=LEAN, env=dict(os.environ,LEAN_NUM_THREADS='2',DSIG_THREADS='2'),check=True)
    return out.read_bytes()


def packet(meta, proof, selector='verifyReceipt'):
    return sig(selector+'(bytes32,bytes32,bytes)')+meta+word(96)+blob(proof)


def fixtures():
    for f in sorted((ART/'kats').glob('s128_*.meta.bin')):
        tag = f.name.split('.')[0]
        yield tag, f.read_bytes(), (ART/'kats'/(tag+'.bin')).read_bytes()


def benchmark(c, init):
    original = c.deploy('PikkuFoldVerifier')
    deployed = c.send('Optimized',None,init,scope='deployment')['contractAddress']
    assert c.rpc('eth_getCode',deployed,'latest')=='0x'+init[11:].hex()
    print('runtime bytes:',len(init)-11,flush=True)
    for name, meta, proof in fixtures():
        data = packet(meta,proof)
        assert c.read(original,data)==word(1)==c.read(deployed,data)
        assert c.read(deployed,packet(meta,proof,'verifyPikkuFold'))==word(1)
        for k in (0,64,len(proof)//2,len(proof)-49,len(proof)-1):
            changed = bytearray(proof)
            changed[k] ^= 1
            for target in [original,deployed]:
                c.reject(target,packet(meta,changed))
        for target in [original,deployed]:
            c.reject(target,packet(meta,proof[:-1]))
            c.reject(target,packet(meta[:-1]+bytes([meta[-1]^1]),proof))
        base = c.send('baseline '+name,original,data,scope='fold')
        measured = c.send('updated '+name,deployed,data,scope='fold')
        print('gas saved:',int(base['gasUsed'],16)-int(measured['gasUsed'],16),flush=True)


# The diagnostic image has its own dispatch. The measured image is always
# the unmodified top-level Lean program and has no such selectors.
PROBE = """
namespace Dreggference.Evm
open EvmDsl
private def pikkuProbe : EvmProg :=
  let is (i : Nat) := eEq (eCalldataLoad (pushNat 0)) (pushNat i)
  let ret (ptr n : Nat) := seqList [pushNat n, pushNat ptr, .halt .returnOp]
  { fns := pikkuFoldVerifierProg.fns
    main := seqList [
      whenDo (is 1) (seqList [
        setVar 32 (pushNat 32), .callFn fnIdxUnpackK8,
        returnWords [getVar 45, getVar 46, getVar 47]]),
      whenDo (is 2) (seqList [
        setVar 13 (pushNat 32), setVar 22 (pushNat 0), setVar 23 (pushNat 0),
        jlCache8, mstore (pushNat (memJl+256)) (getVar 22), ret memJl 288]),
      whenDo (is 3) (seqList [
        setVar 23 (pushNat 0), setVar 24 (eCalldataLoad (pushNat 32)),
        setVar 25 (eMod (eSub (pushNat pkfQ49) (getVar 24)) (pushNat pkfQ49)),
        mstore (pushNat memHBits) (eCalldataLoad (pushNat 64)),
        pkfNibbleRow, ret memHSwar 2048]),
      .callFn fnIdxInitTbls,
      whenDo (is 4) (ret memCosSin 16384),
      whenDo (is 5) (seqList [
        setVar 32 (eCalldataLoad (pushNat 32)), setVar 33 (eCalldataLoad (pushNat 64)),
        .callFn fnIdxChalOp18,
        mstore (pushNat (memChalItems+2560)) (getVar 45), ret memChalItems 2592]),
      whenDo (is 6) (seqList [
        calldataCopy (pushNat memDftLane) (pushNat 32) (pushNat 512),
        setVar 32 (pushNat memCrtFwdW), .callFn fnIdxDft16, ret memDftLane 512]),
      whenDo (is 7) (seqList [
        calldataCopy (pushNat memDftLane) (pushNat 32) (pushNat 512),
        setVar 32 (pushNat memCrtInvW), .callFn fnIdxDft16, ret memDftLane 512]),
      whenDo (is 8) (seqList [
        setVar 24 (eCalldataLoad (pushNat 32)),
        calldataCopy (pushNat memEqBuf) (pushNat 64) (pushNat 1024),
        signedCore 0, signedCore 1, ret memTrace 64]),
      .halt .invalid] }
end Dreggference.Evm
"""


def differential(c, root):
    from math import pi, cos
    from random import Random
    import struct
    rng = Random(20261215)
    q = (1<<49)-2911
    code = emit(root,SOURCE.read_text()+PROBE,'Probe',program='pikkuProbe')
    addr = c.send('kernels',None,code,scope='probe')['contractAddress']

    def call(i,data=b''):
        out = c.read(addr,word(i)+data)
        assert len(out)%32==0
        return [int.from_bytes(out[j:j+32],'big') for j in range(0,len(out),32)]

    def pack(xs):
        return sum(x<<(k*64) for k,x in enumerate(xs))

    # Every position, including both halves sharing byte 24. Ensure
    # following bytes never contaminate an otherwise canonical limb.
    for i in range(8):
        for v in [0,1,q-1,q,(1<<49)-1]:
            xs = [rng.randrange(q) for _ in range(8)]
            xs[i] = v
            u = sum(x<<(49*j) for j,x in enumerate(xs)).to_bytes(49,'little')
            assert call(1,u+rng.randbytes(32))==[int(v<q),pack(xs[:4]),pack(xs[4:])]
    for _ in range(8):
        a = [-(1<<31),(1<<31)-1,0,-1,1] + [rng.randrange(-1<<31,1<<31) for _ in range(3)]
        rng.shuffle(a)
        assert call(2,struct.pack('<8i',*a)) == [q+x for x in a]+[sum(x*x for x in a)]
    for mu in [0,1,q//2,q-1,rng.randrange(q)]:
        mask = bytes(range(32))
        z = call(3,word(mu)+mask)
        vals = [(-mu if (b>>k)&1 else mu)%q for b in mask for k in range(8)]
        assert z==[pack(vals[j:j+4]) for j in range(0,256,4)]

    # No floating point in the verifier. This independent table only
    # checks the pinned integers, with exact quadrantal rotations.
    re = [round(65536*cos(2*pi*i/512)) for i in range(512)]
    im = [re[(i-128)%512] for i in range(512)]
    tbl = call(4)
    assert len(tbl)==512
    frequencies = set()
    for k in range(1,128,4):
        for j in range(4):
            f = k+128*j
            frequencies.add(min(f,512-f))
            for u in range(512):
                v = f*u%512
                got = tbl[k*u%512]>>(64*j)&((1<<64)-1)
                assert got == re[v]+65536+((im[v]+65536)<<32)
    assert frequencies==set(range(1,256,2))
    outcomes = set()
    for trial in range(64):
        *items,accepted = call(5,rng.randbytes(32)+word(trial))
        assert len(items)==80 and len({u%256 for u in items})==80
        norm = max(sum(re[k*u%512] for u in items)**2 +
                   sum(im[k*u%512] for u in items)**2 for k in frequencies)
        assert accepted == int(norm <= (18*65536-57)**2)
        outcomes.add(accepted)
    assert outcomes == {0,1}
    for mode,root in [(6,69565020411273),(7,pow(69565020411273,-1,q))]:
        for _ in range(4):
            vals=[rng.randrange(q) for _ in range(16)]
            raw=b''.join(word(vals[int(f'{i:04b}'[::-1],2)]) for i in range(16))
            assert call(mode,raw)==[sum(v*pow(root,i*j,q) for i,v in enumerate(vals))%q for j in range(16)]
    for bits in range(1,5):
        for mask in [0,1,(1<<(1<<bits))-1,rng.getrandbits(1<<bits)]:
            cols = []
            for k in range(8):
                col=[rng.randrange(q) for _ in range((1<<bits)-1)]
                col.append((int(k==0)-sum(col))%q)
                cols.append(col+[q-1]*(16-len(col)))
            encoded=b''.join(word(pack(xs[:4]))+word(pack(xs[4:])) for xs in zip(*cols))
            wanted=[sum(-x if (mask>>i)&1 else x for i,x in enumerate(col[:1<<bits]))%q for col in cols]
            assert call(8,word(mask)+encoded)==[pack(wanted[:4]),pack(wanted[4:])]
    print('Unpack, signed JL, signs, 65536 spectral pairs, 64 spectra, DFTs and all four core widths passed')


class BridgeControl(Local):
    def __init__(self,rpc,init):
        super().__init__(rpc)
        self.init=init

    def deploy(self,name):
        if name=='PikkuFoldVerifier':
            return self.send('optimized',None,self.init,scope='deployment')['contractAddress']
        return super().deploy(name)


def profile(c,root):
    tags=['-- W5_09 M8:', '-- Check exact integer JL','-- Initialize 384-bit','-- Draw `N_tr',
          '-- Draw `gamma_tr','-- Absorb `0x30','-- Unpack canonical `u_fresh','-- Init CRT16',
          '-- Derive Kronecker','-- Precompute all `32`','-- Evaluate all `6`','-- Exact float-free Q16']
    src=SOURCE.read_text()
    for i,t in enumerate(tags):
        assert src.count('    '+t)==1,t
        src=src.replace('    '+t,f'    mstore (pushNat {0x24000+i*32}) eGas,\n    '+t)
    fields=[f'eMload (pushNat {0x24000+i*32})' for i in range(len(tags))]
    src=src.replace('    returnWords [getVar 45]','    returnWords ['+', '.join(fields+['eGas'])+']')
    addr=c.send('profile',None,emit(root,src,'Profile'),scope='deployment')['contractAddress']
    for name,meta,proof in fixtures():
        g=c.read(addr,packet(meta,proof))
        gs=[int.from_bytes(g[i:i+32],'big') for i in range(0,len(g),32)]
        assert len(gs)==len(tags)+1
        print(name,dict(zip(tags,[a-b for a,b in zip(gs,gs[1:])])),flush=True)


def scoped_forge(root,init):
    # Keep the checkout and every shared artifact unchanged.
    shutil.copytree(ART.parent/'src',root/'src')
    shutil.copy(ART.parent/'foundry.toml',root)
    shutil.copytree(ART,root/'artifacts')
    (root/'artifacts/PikkuFoldVerifier.bin').write_bytes(init[11:])
    (root/'artifacts/PikkuFoldVerifier.init.bin').write_bytes(init)
    (root/'test').mkdir()
    for src in ['DreggFiTestHelpers.sol','PikkuFoldVerifier.t.sol']:
        shutil.copy(ART.parent/'test'/src,root/'test')
    subprocess.run(['forge','test','--offline','-j2','--use','0.8.30',
                    '--match-path','test/PikkuFoldVerifier.t.sol','-vv'],
                   cwd=root,check=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--profile',action='store_true')
    args=p.parse_args()
    with TemporaryDirectory() as td, local_osaka() as rpc:
        if args.profile:
            profile(Local(rpc),Path(td))
        else:
            init=emit(Path(td),SOURCE.read_text(),'Pikku')
            benchmark(Local(rpc),init)
            bridge(BridgeControl(rpc,init))
            differential(Local(rpc),Path(td))
            scoped_forge(Path(td),init)
